import ForestBoundary

/-! Every actual triple reduction can also be encoded by a finished entry. This gives an exact formulation of the open proof obligation for the tables. -/

noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

namespace Forests

variable {α : Type} [DecidableEq α] {F A B C : Family α} {t u q : Row α}

theorem finish_of_reduction (o : Sets 3 F) (p : Reduction 2 F) : Finished F := by
  obtain ⟨A,m,a,g,C,k,e,h⟩ := p
  let H : Row α → Prop := fun t => t ∈ F ∧ Neighbour 2 A t
  let B : Row α → Prop := fun l => ∃ u ∈ F, ¬ H u ∧ incident u l
  have b : ∀ t ∈ A, H t := by
    intro t i
    exact ⟨m i,t,i,by rw [inter_self,o _ (m i)];decide⟩
  obtain ⟨x,i⟩ := a
  refine ⟨fun _ => False,H,B,fun _ => False,fun _ => False,0,[],?_,
    le_refl _,fun _ v => False.elim v,⟨x,b x i⟩,fun _ v => v.1,?_⟩
  · refine ⟨A.toList,C.toList,fun t v => b _ (mem_toList.mp v),list_separated g,?_,?_,?_,?_⟩
    · intro t j
      obtain ⟨q,y,z⟩ := h t j.1 j.2
      exact ⟨q,⟨k q y,z⟩,.inl (mem_toList.mpr y)⟩
    · rintro t j q v ⟨u,n,d,w⟩
      exact d ⟨n,t,mem_toList.mp j,share_pair.mpr ⟨q,w,v⟩⟩
    · intro _ _ _ _ v
      exact False.elim v
    rw [length_toList,length_toList]
    omega
  intro _ _ u n d q _ v
  exact .inr ⟨⟨u,n,d,v⟩,fun w => False.elim w⟩

theorem finished_iff (o : Sets 3 F) : Finished F ↔ Reduction 2 F :=
  ⟨fun h => table_reduction o h.extract,finish_of_reduction o⟩

theorem tables_iff (o : Sets 3 F) :
    ForestCovers.reduction incident (fun t => t ∈ F) ↔ Reduction 2 F :=
  ⟨table_reduction o,fun p => (finish_of_reduction o p).extract⟩

theorem principle_iff (α : Type) [DecidableEq α] :
    TriplePrinciple α ↔ ∀ F : Family α, Sets 3 F → F.Nonempty → Apex F → Finished F :=
  ⟨fun h F o n a => (finished_iff o).mpr (h F o n a),
   fun h F o n a => (finished_iff o).mp (h F o n a)⟩

end Forests

end Representatives.Positions
