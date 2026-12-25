module

public import ThreeFixed
import all PrivateDirections

/-! A designated single has no A neighbor and can always be activated. The other book in a putative donation would coincide with the designated single. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

theorem book_double (r' : Ticket Y t v) :
    Double 3 F M r'.center r'.first r'.aux := by
  refine ⟨r'.info.A.first.1,r'.info.B.first.1,r'.info.distinct,?_,r'.complete⟩
  rw [r'.first_move.gone_eq,r'.aux_move.gone_eq,r'.book_cut (book_only r')]

theorem no_partner (r' : Ticket Y t v) : ¬∃ w, Donates 3 F M w r'.center := by
  rintro ⟨w,n,H,d,x,y⟩
  obtain ⟨g,h⟩ := (book_double r').envelope Y.frame x
  rw [r'.first_move.gone_eq] at g
  have a : Y.drop v ∈ w := g ▸ y.base
  have i : gone v t ∈ H \ r'.center := by
    refine mem_sdiff.mpr ⟨?_,r'.first_move.fresh.2⟩
    rw [h,coverRow,r'.first_move.reverse.gone_eq]
    exact mem_insert_self _ _
  have j := Y.frame.complement (x.out_size Y.frame) y.mem x.mem n y.sub x.sub i
  have b := Y.move r'.single
  have f : gone v t ≠ Y.drop v := (Y.base_mem.mp r'.direction_base).2
  have m := plus Y.frame y.mem r'.info.A.right.1 f j a r'.main.lost.1 b.lost.1
  exact (mem_rich.mp y.rich).2 (m.symm ▸ r'.info.J)

theorem special_free (L : Fixed Y A) (s : Special 3 F M t v) (miss : ¬Hits A t) :
    ¬ Owed Y A v := by
  obtain ⟨r'⟩ := s.ticket Y
  obtain ⟨b,_,h⟩ := (L.paid _ r'.rich_mem).extra ⟨_,_,book_double r'⟩ (no_partner r')
  have j : Y.tip v = b := by_contra fun ng =>
    miss (r'.centre_move.reverse.hit (h _ r'.centre_move.fresh.1 ng))
  have g : gone t v ∈ r'.center := r'.centre_move.keep r'.main.fresh.1 r'.hole_cross.symm
  have i := h _ g (fun e => r'.outer_ok.2 (e.trans j.symm))
  have mv := Y.move r'.single
  have p := r'.first_move.lost.1
  have c := r'.centre_move.fresh.1
  have m := Y.frame.rep_size r'.info.A.left.1
  have e := card_erase_add_one g
  have x : Y.drop v ≠ gone t v := fun f => r'.outer_ok.1 (f ▸ mv.lost.1)
  have f : Y.drop v ≠ Y.tip v := fun f => mv.fresh.2 (f ▸ mv.lost.1)
  have y := short (by omega : #(r'.center.erase (gone t v)) = 2)
    (mem_erase.mpr ⟨x,p⟩) (mem_erase.mpr ⟨r'.outer_ok.2.symm,c⟩) f
  rw [y] at i
  exact fun q => q.2 ⟨_,i,subset_insert _ _⟩

end PrivateCover.Full.Three
