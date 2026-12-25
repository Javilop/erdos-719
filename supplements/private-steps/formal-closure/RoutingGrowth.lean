module

public import RoutingLinks

/-! Adding a word along an edge introduces at most one new symbol. Stop one word early to get the strict version. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Routing
open Finset
open scoped Classical
set_option autoImplicit false

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  {S I J K : Finset ι} {i j l : ι} {L : ι → Finset (Finset σ)}
  {V B : Finset (Finset σ)} {z w : Finset σ} {y : σ}
  {tag : ι → σ} {bad : ι → ι → Finset σ → Prop}
  {paint : ι → Finset σ → σ → Bool} {mark : ι → σ → Prop}

variable (r : Rules S L tag bad paint mark)

include r

omit [DecidableEq ι] in
theorem add_word (hi : i ∈ S) (x : z ∈ L i) (t : w ∈ L i) (p : z ∈ B) :
    #(alphabet (insert w B)) ≤ #(alphabet B)+1 := by
  have a : z ∩ w ⊆ alphabet B ∩ w :=
    inter_subset_inter (word_sub p) (Subset.refl _)
  have f := (r.share i hi z x w t).trans (card_le_card a)
  have g := card_union_add_card_inter (alphabet B) w
  have h := r.size i hi w t
  rw [alphabet,biUnion_insert,id_eq,union_comm]
  change #(alphabet B ∪ w) ≤ #(alphabet B)+1
  omega

omit [DecidableEq ι] in
theorem root_grow (s : I ⊆ S) (a : z ∈ words L I) (h : Runs I L z)
    (Q : Finset (Finset σ) → Prop) (q : Q {z})
    (step : ∀ B ⊆ words L I, z ∈ B → #(alphabet B) ≤ #B+2 → Q B →
      ∀ i ∈ I, ∀ u ∈ L i, ∀ v ∈ L i, u ∈ B → v ∉ B → Q (insert v B))
    (j : ℕ) (n : 0 < j) (m : j ≤ #(words L I)) :
    ∃ B ⊆ words L I, z ∈ B ∧ #B = j ∧ #(alphabet B) ≤ #B+2 ∧ Q B := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · obtain ⟨i,hi,w⟩ := mem_words.mp a
      refine ⟨{z},singleton_subset_iff.mpr a,mem_singleton_self _,by simp [e],?_,q⟩
      simp [alphabet,r.size i (s hi) z w]
    obtain ⟨B,sub,b,y,c,x⟩ := ih (by omega) (by omega)
    have ne : B ≠ words L I := fun eq => by rw [eq] at y;omega
    obtain ⟨i,hi,u,l,v,t,p,d⟩ := h B sub b ne
    have grow := add_word r (s hi) l t p
    have count := card_insert_of_notMem d
    exact ⟨insert v B,insert_subset_iff.mpr ⟨mem_words.mpr ⟨i,hi,t⟩,sub⟩,
      mem_insert_of_mem b,by omega,by omega,step B sub b c x i hi u l v t p d⟩

omit [DecidableEq ι] in
theorem root_full (s : I ⊆ S) (a : z ∈ words L I) (h : Runs I L z)
    (Q : Finset (Finset σ) → Prop) (q : Q {z})
    (step : ∀ B ⊆ words L I, z ∈ B → #(alphabet B) ≤ #B+2 → Q B →
      ∀ i ∈ I, ∀ u ∈ L i, ∀ v ∈ L i, u ∈ B → v ∉ B → Q (insert v B)) :
    #(alphabet (words L I)) ≤ #(words L I)+2 ∧ Q (words L I) := by
  obtain ⟨B,sub,_,y,c,x⟩ := root_grow r s a h Q q step _ (card_pos.mpr ⟨_,a⟩) le_rfl
  rw [← eq_of_subset_of_card_le sub y.ge]
  exact ⟨c,x⟩

omit [DecidableEq ι] in
theorem alphabet_bound (s : I ⊆ S) (a : z ∈ words L I) (h : Runs I L z) :
    #(alphabet (words L I)) ≤ #(words L I)+2 :=
  (root_full r s a h (fun _ => True) trivial (by intros;trivial)).1

omit [DecidableEq ι] in
theorem penultimate (s : I ⊆ S) (a : z ∈ words L I) (h : Runs I L z)
    (large : 2 ≤ #(words L I)) :
    ∃ B ⊆ words L I, z ∈ B ∧ #B+1 = #(words L I) ∧ #(alphabet B) ≤ #(words L I)+1 := by
  obtain ⟨B,sub,b,y,c,_⟩ := root_grow r s a h (fun _ => True) trivial (by intros;trivial)
    (#(words L I)-1) (by omega) (by omega)
  exact ⟨B,sub,b,by omega,by omega⟩

end PrivateCover.Routing
