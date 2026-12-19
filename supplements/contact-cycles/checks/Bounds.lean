/-
  Boundary size, matching algebra and the contact-cycle argument.
  Lean 4.34.1 with the default prelude.
-/
namespace ContactCycles

private theorem distinctMap {α β : Type} (f : α → β)
    (inj : ∀ i j, f i = f j → i = j) (xs : List α) (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨avoid, rest⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih rest⟩
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    exact avoid ((inj y x eq) ▸ hy)

-- A fixed exposed facet f has r codimension-one subfaces.
-- Each subface lies in another exposed facet, and such a facet
-- contains at most one of the specified subfaces.
theorem boundary_size {α : Type} {r : Nat} (through : Fin r → α → Prop)
    (boundary : List α) (f : α) (hf : f ∈ boundary)
    (paired : ∀ i, ∃ g, g ∈ boundary ∧ g ≠ f ∧ through i g)
    (onlyOne : ∀ i j g, g ∈ boundary → g ≠ f → through i g → through j g → i = j) :
    r + 1 ≤ boundary.length := by
  let g := fun i => Classical.choose (paired i)
  have spec (i : Fin r) : g i ∈ boundary ∧ g i ≠ f ∧ through i (g i) :=
    Classical.choose_spec (paired i)
  have inj : ∀ i j, g i = g j → i = j := by
    intro i j eq
    apply onlyOne i j (g i) (spec i).1 (spec i).2.1 (spec i).2.2
    exact eq.symm ▸ (spec j).2.2
  have fresh : f ∉ (List.finRange r).map g := by
    intro mem
    obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
    exact (spec i).2.1 eq
  have unique := List.nodup_cons.mpr ⟨fresh, distinctMap g inj _ (List.nodup_finRange r)⟩
  have inside : f :: (List.finRange r).map g ⊆ boundary := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h.symm ▸ hf
    obtain ⟨i, _, eq⟩ := List.mem_map.mp h
    exact eq ▸ (spec i).1
  simpa only [List.length_cons, List.length_map, List.length_finRange] using
    unique.length_le_of_subset inside

-- With deletion size d and q odd components, write n = d + q + t.
-- Edges at the deletion cost at most k*d, other edges at most k*t/2.
theorem matching_inequality {k n d q t e m : Nat}
    (rest : n = d + q + t) (berge : n + d = 2*m + q)
    (edges : 2*e ≤ 2*(k*d) + k*t) : 2*e ≤ k*(2*m) := by
  have h : 2*m = 2*d+t := by omega
  rw [h, Nat.mul_add, Nat.mul_left_comm k 2 d]
  exact edges

theorem shadow_cost {k n e m o facets cost : Nat}
    (count : facets + e = k*n)
    (matching : 2*e ≤ k*(2*m+o)) (pay : cost+m ≤ n) :
    2*k*cost ≤ 2*facets + k*o := by
  have bound := Nat.mul_le_mul_left k pay
  rw [Nat.mul_add] at bound
  rw [Nat.mul_add, Nat.mul_left_comm k 2 m] at matching
  rw [Nat.mul_assoc]
  omega

-- At one cycle the option counts are a,b. At all other cycles
-- the two column sums are c,d and the sum of the minima is t.
theorem balanced {a b c d t : Nat}
    (enough : 2 ≤ min a b + t) (left : t ≤ c) (right : t ≤ d)
    (cap : a+b+c+d ≤ 4) : a = b ∧ c = d ∧ a+b+c+d = 4 := by
  omega

theorem odd_six {n a b c : Nat}
    (lengths : 2*n = 4*a + 6*b + 8*c) (odd : n % 2 = 1) :
    b % 2 = 1 := by
  omega

theorem total {s r h residual facets odd unused : Nat}
    (count : facets + unused = 4*s) (spare : 4*odd ≤ unused)
    (estimate : 8*residual ≤ 2*facets + 4*odd) :
    2*s + 3*r + 4*h + residual + ((unused+7)/8) ≤ 3*(s+r+h)+h := by
  omega


-- The extra labels and two rounds of graph matching.
theorem availability {h s p u mu delta : Nat}
    (cap : 4*h+2*s ≤ u + (4*s - 2*p)) (fit : 2*p ≤ 4*s)
    (defn : delta + p = s + mu) :
    4*h + 2*mu ≤ u + 2*delta := by
  omega

def capacity (a b : Nat) : Nat := if a > b then 2 else if a = b then 1 else 0

theorem capacity_reversal (a b : Nat) :
    capacity a b + capacity b a = 2 := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have e : a ≠ b := by omega
    have d : ¬ a > b := by omega
    simp [capacity, h, e, d]
  · subst b
    simp [capacity]
  · have e : b ≠ a := by omega
    have d : ¬ b > a := by omega
    simp [capacity, h, e, d]

theorem reserved_faces {oA oC rho delta : Nat}
    (six : 4*oA + 6*oC ≤ rho) (cover : rho ≤ 4*delta + 2*(oA+oC)) :
    rho - 4*oA ≤ 6*delta := by
  omega

-- q counts initial cycle purchases containing the fixed pair.
-- E may be negative and is therefore represented by an integer.
theorem fixed_pair {s p h q mu delta positions free served edges left E : Int}
    (defn : delta + p = s + mu)
    (count : positions ≤ 4*s - q + E - 2*p)
    (supplied : 2*E ≤ edges)
    (discard : edges ≤ left + 6*delta + 4*mu)
    (bipartite : left ≤ 2*served)
    (account : 2*s - q + 2*h ≤ free + (positions - served)) :
    2*h ≤ free + 5*delta := by
  omega

theorem barrier_equality {s p mu d q e : Nat}
    (shadow : 4*s + e = 4*p)
    (tight : s+mu = p) (berge : p + d = 2*mu + q) (size : d+q ≤ p) :
    e = 4*mu ∧ 4*d + 2*(p-d-q) = e := by
  omega

-- Charge each incident triple by 6, 3 or 2 according to whether it
-- has one, two or three points off the fixed face.
theorem two_pairs_at_tip {single other : Nat}
    (endpoints : 2 ≤ single) (multiple : (2 + single + other) % 3 = 0) :
    22 ≤ 12 + 3*single + 2*other := by
  omega

-- z named tips, b of them having only two triples through pairs of
-- the fixed face. There are also t unnamed tips through its pairs.
theorem five_witnesses {z b t size a₁ a₂ a₃ : Nat} (small : z ≤ 5)
    (upper : size + 4 ≤ 4*z) (charge : 18*z + 4*b + 12*t ≤ 6*size)
    (full : b = 0 → size = 3*z → (2*z) % 3 = 0)
    (omissions : a₁ + a₂ + a₃ = b)
    (even : t = 0 → (z-a₁) % 2 = 0 ∧ (z-a₂) % 2 = 0 ∧ (z-a₃) % 2 = 0) :
    False := by
  omega

theorem two_pair_account {heavy light budget : Nat}
    (many : 6 ≤ heavy + light) (restricted : heavy ≤ 4)
    (capacity : light ≤ 2*budget) : 1 ≤ budget := by
  omega

theorem search_count {p mu z matched rest : Nat}
    (upper : matched ≤ mu) (witnesses : rest ≤ z)
    (enough : matched + rest = mu + z) (packing : 2*matched + rest ≤ p) :
    matched = mu ∧ rest = z ∧ 2*mu + z ≤ p := by
  omega

#print axioms boundary_size
#print axioms matching_inequality
#print axioms shadow_cost
#print axioms balanced
#print axioms odd_six
#print axioms total

#print axioms availability
#print axioms capacity_reversal
#print axioms reserved_faces
#print axioms fixed_pair
#print axioms barrier_equality
#print axioms two_pairs_at_tip
#print axioms five_witnesses
#print axioms two_pair_account
#print axioms search_count

end ContactCycles
