import ForestFinish

/-! Public interfaces. Corollary 10 and Lemma 7 need no triple principle. Only the applications identified below use that premise. -/

noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}


open Forests

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq γ]
  {X Y : Finset ι} {r₀ : ι → Row β} {π : β → α} {ρ : α → γ}
  {f₀ : ι → Family β} {weight : α → ℕ}

-- All four-set results in this group are unconditional.
theorem checkMain (size : ∀ t ∈ F, #t = 4) (sub : A ⊆ F)
    (pack : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → #(t ∩ u) ≤ 2)
    (comp : ∀ B ⊆ A, B.Nonempty →
      (∀ Z ⊂ B, Z.Nonempty → ∃ t ∈ Z, ∃ u ∈ B \ Z, #(t ∩ u) = 2) →
      (∀ t ∈ B, ∀ u ∈ A, #(t ∩ u) = 2 → u ∈ B) → 2 * #B ≤ #(B.biUnion id))
    (max : #A = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  component_bound size sub pack (fun B d => comp B d.subset d.some d.connected d.closed) max

theorem checkAlternative (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (d : ComponentSize A) :
    (∃ B ⊆ F, (∀ t ∈ B, ∀ u ∈ B, t ≠ u → #(t ∩ u) ≤ 2) ∧ #B = #A + 1) ∨
    ∃ C : Family α, ((∀ q ∈ C, #q = 3) ∧ ∀ t ∈ F, ∃ q ∈ C, q ⊆ t) ∧ #C ≤ 3 * #A :=
  component_alternative o m l d

theorem checkApplication (h : C ⊆ W.powersetCard 3)
    (m : A ⊆ tetrahedra W C) (l : Packing A) (d : ComponentSize A)
    (n : #A = packingNumber (tetrahedra W C)) :
    ∃ B, Partition W C B ∧ #B + 3 * packingNumber (tetrahedra W C) = #C ∧ #B ≤ exThree W :=
  component_decomposition h m l d n

theorem checkConnected (o : ∀ t ∈ B, #t = 4) (p : ConnectedBy PairEdge B)
    (h : 2 * #B ≤ #(ground B)) : ∀ C ⊆ B, 2 * #C ≤ #(ground C) :=
  connected_hall o p h

theorem checkHall (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (s : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) : FullOutcome F #A :=
  hall_alternative o m l s

theorem checkShield (p : Input F A J) (m : Marks A mark)
    (h : ∀ r ∈ A, ∀ t ∈ F, mark r ⊆ t → (¬∃ g ∈ J, Touch t g.1 ∧ Touch t g.2) →
      ∀ g ∈ J, Avoid t g.1 ∧ Avoid t g.2) : FullOutcome F (#A + #J) :=
  protected_alternative p m h

theorem checkWalk (o : Product F S P) (s : Shield F S P)
    (n : #S + #P = packingNumber F) :
    ∃ I k, Switches F P S I k ∧ k ≤ #F ∧ I.image Prod.fst = S.image Prod.fst ∧
      Product F I P ∧ #I = #S ∧ ∃ assign, Assignment F I P ∅ assign :=
  shield_assignment o s n

theorem checkCost (d : Switches F P S I n) :
    n + #(both F I P) ≤ #(both F S P) ∧ #I = #S ∧ I.image Prod.fst = S.image Prod.fst :=
  d.cost

theorem checkGain (d : Switch F S P i j t u) (l : Switch F S P j i t v) :
    Trade F S P {i,j} ∅ {t,u,v} :=
  d.trade l

-- Lemma 7, with indexed edges and with repetitions allowed after projection.
theorem checkLists [DecidableEq β] (d : ∀ i ∈ X, #(r₀ i) = 3 ∨ #(r₀ i) = 4) :
    (∃ G : ι → Family β, (∀ i ∈ X, #(G i) = (if #(r₀ i) = 4 then 2 else 1) ∧
      (∀ t ∈ G i, t ⊆ r₀ i ∧ #t = 2) ∧ ∀ t ∈ G i, ∀ u ∈ G i, t ≠ u → Disjoint t u) ∧
      ∀ Z ⊆ batch G X, Z.Nonempty → #Z < #(Z.biUnion fun e => e.2.image π)) ↔
      ∀ Y ⊆ X, Y.Nonempty → (∑ i ∈ Y, if #(r₀ i) = 4 then 2 else 1) <
        #(Y.biUnion fun i => (r₀ i).image π) :=
  list_criterion (π := π) (r₀ := r₀) (X := X) d

theorem checkInject (d : Acyclic r₀ π X) (k : ∀ i ∈ X, #(r₀ i) = 2) :
    Set.InjOn (fun i => (r₀ i).image π) ↑X :=
  d.inject k

theorem checkLift (p : Acyclic r₀ π X) (d : Collapsed r₀ π ρ X)
    (q : Acyclic r₀ (ρ ∘ π) Y) : Acyclic r₀ π (X ∪ Y) :=
  p.lift d q

theorem checkUndo [DecidableEq β] (h : Select r₀ π X f₀) {D : Family β} (p : Forest D)
    (b : Collapsed id id π D) : Forest (D ∪ raw f₀ X) :=
  h.lift p b

-- Forest construction for Corollaries 8 and 9.
theorem checkMaximal (o : ∀ t ∈ A, #t = 4) (a : ∀ t ∈ F, ∃ u ∈ A, 3 ≤ #(t ∩ u))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    ∃ D : Family α, ((∀ t ∈ D, #t = 2) ∧ Acyclic id id D) ∧ ∀ t ∈ F, ∃ q ∈ D, q ⊆ t :=
  maximal_forest (F := F) (A := A) o a d

theorem checkProduct (p : Input F A J) (n : #A + #J = packingNumber F)
    (e : Forest (endPairs (foldAll J)))
    (l : ∀ g ∈ foldAll J, ∀ x ∈ g.2, ∀ y ∈ g.2, ρ x = ρ y)
    (h : ∀ B ⊆ A, ∀ I ⊆ foldAll J, B.Nonempty ∨ I.Nonempty →
      2 * #B + #I < #((ground B ∪ I.biUnion Prod.fst).image ρ)) :
    ∃ D, Forest D ∧ ∀ t ∈ F, Hits D t :=
  product_forest (ρ := ρ) p n e l h

-- Unconditional transfers and the actual rank-r partition.
theorem checkNeighbourhood (o : Sets (#H + 3) F) (p : Reduction 2 (link F H)) :
    ∃ B ⊆ F, B.Nonempty ∧ SeparatedRows (#H + 2) B ∧
      ∃ C, Sets (#H + 2) C ∧ #C ≤ (#H + 2) * #B ∧
        ∀ t ∈ F, Neighbour (#H + 2) B t → Hits C t :=
  lift_reduction o p

theorem checkRecursion (o : Sets (n + 1) F)
    (s : ∀ A ⊆ F, A.Nonempty → Reduction n A) :
    ∃ B ⊆ F, SeparatedRows n B ∧ ∃ C, Sets n C ∧ #C ≤ n * #B ∧ ∀ t ∈ F, Hits C t :=
  reductions_suffice o s

theorem checkPrefix (h : InForest F A) :
    ∀ B ⊆ F, B.Nonempty → ∃ H, #H = 1 ∧ (link B H).Nonempty ∧ Apex (link B H) :=
  h.prefix

theorem checkRank (h : F ⊆ W.powersetCard n) (p : Joint n (complete n W F)) :
    ∃ C : Family α,
      ((∀ t ∈ C, t ⊆ W ∧ (#t = n ∨ #t = n + 1) ∧ t.powersetCard n ⊆ F) ∧
      ∀ q ∈ F, ∃! t, t ∈ C ∧ q ⊆ t) ∧
      #C + n * rankPacking n (complete n W F) = #F ∧ #C ≤ extremal n W :=
  p.conclusion h

-- The remaining signatures take the exact reduction claim of Theorem 1 as a hypothesis.
theorem checkForest (u : ∀ B : Family α, (∀ t ∈ B, #t = 3) → B.Nonempty →
    (∃ a : α, ∃ D : Family α, Forest D ∧ (∀ t ∈ D, a ∉ t) ∧
      ∀ t ∈ B, a ∉ t → Hits D t) → Reduction 2 B)
    (o : Sets 4 F) (h : InForest F A) : coverNumber F ≤ 3 * packingNumber F :=
  forest_bound u o h

theorem checkCorEight (u : TriplePrinciple α) (o : Sets 4 F) (m : A ⊆ F) (l : Packing A)
    (a : ∀ t ∈ F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    coverNumber F ≤ 3 * packingNumber F :=
  maximal_bound u o m l a d

theorem checkCorNine (u : TriplePrinciple α) (p : Input F A J) (n : #A + #J = packingNumber F)
    (e : Forest (endPairs (foldAll J))) (l : Contracts (foldAll J) ρ)
    (h : Projected A (foldAll J) ρ) : coverNumber F ≤ 3 * packingNumber F :=
  product_bound u p n e l h

theorem checkOrder (u : TriplePrinciple α) (o : Sets (n + 3) F)
    (h : ∀ H, #H = n → (firstLink F weight H).Nonempty → Apex (firstLink F weight H)) :
    Joint (n + 2) F :=
  ordered_bound (weight := weight) u o h

theorem checkDecomposition (u : TriplePrinciple α) (h : F ⊆ W.powersetCard (n + 2))
    (p : OrderedTest n (complete (n + 2) W F) weight) : Concludes (n + 2) W F :=
  ordered_decomposition u h p

-- The earlier table file is restricted to types in the first universe.
theorem checkTables {δ : Type} [DecidableEq δ] {G : Family δ} (o : Sets 3 G) :
    ForestCovers.reduction (fun t q : Row δ => #q = 2 ∧ q ⊆ t) (fun t => t ∈ G) ↔
      Reduction 2 G :=
  tables_iff o

theorem checkFinish {δ : Type} [DecidableEq δ] {G : Family δ} (o : Sets 3 G) :
    Finished G ↔ Reduction 2 G :=
  finished_iff o

theorem checkPrinciple (δ : Type) [DecidableEq δ] :
    TriplePrinciple δ ↔ ∀ G : Family δ, Sets 3 G → G.Nonempty → Apex G → Finished G :=
  principle_iff δ

end Representatives.Positions
