module

public import UniqueConclusion
public import HistoricalSharp
import all PrivateDirections

/-! Bit i denotes vertex i of Fin 7. We check the finite popcount identity and prove the bijection with subsets and the intersection formula. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission PrivateReplacements.Sharp
open scoped Classical
set_option autoImplicit false

variable {F A B M N H : Finset (Finset (Fin 7))} {s t u v w p q : Finset (Fin 7)}
  {L : List (BitVec 7)} {x y z a b c d : BitVec 7}


def unpack (x : BitVec 7) := univ.filter (fun i : Fin 7 => x.getLsbD i.val)

theorem mem_unpack {i : Fin 7} : i ∈ unpack x ↔ x.getLsbD i.val = true := by
  simp [unpack]

theorem unpack_inj : Function.Injective unpack := by
  intro x y g
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have e : (⟨i,h⟩ : Fin 7) ∈ unpack x ↔ (⟨i,h⟩ : Fin 7) ∈ unpack y := by rw [g]
  exact Bool.eq_iff_iff.mpr (mem_unpack.symm.trans (e.trans mem_unpack))

theorem unpack_surj : Function.Surjective unpack := by
  let f := fun i : Fin 128 => unpack (BitVec.ofFin (w := 7) i)
  have a : Function.Injective f := by
    intro i j h
    exact congrArg BitVec.toFin (unpack_inj h)
  have b : Fintype.card (Fin 128) = Fintype.card (Finset (Fin 7)) := by
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    decide
  intro s
  obtain ⟨i,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨a,b⟩).2 s
  exact ⟨_,e⟩

theorem unpack_and (x y : BitVec 7) : unpack (x &&& y) = unpack x ∩ unpack y := by
  ext i
  simp only [mem_unpack,BitVec.getLsbD_and,Bool.and_eq_true,mem_inter]

set_option maxHeartbeats 2500000 in
theorem unpack_size (x : BitVec 7) : #(unpack x) = x.cpop.toNat := by
  have h : Induced.masks.all (fun r => #(unpack r) == r.cpop.toNat) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_ofFn.mpr ⟨x.toFin,rfl⟩))

theorem pack_touch :
    touches x y = true ↔ 4 ≤ #(unpack x ∩ unpack y) + 1 := by
  rw [←unpack_and,unpack_size,touches,decide_eq_true_eq,ge_iff_le,BitVec.le_def]
  change 3 ≤ _ ↔ _
  omega

theorem pack_avoid :
    touches x y = false ↔ #(unpack x ∩ unpack y) + 2 ≤ 4 := by
  rw [←Bool.not_eq_true,pack_touch]
  omega

theorem touches_self (h : x.cpop = 4#7) : touches x x = true := by
  rw [pack_touch,inter_self,unpack_size,h]
  decide

end PrivateCover.Equality
