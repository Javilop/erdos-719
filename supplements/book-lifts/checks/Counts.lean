/-
Numerical implications only. Checked in Lean 4.34.1.
No combinatorial assertions are assumed as named axioms.
-/
namespace Books

theorem internal (s w f b u q : Nat) (hs : 1 ≤ s) (hw : w ≤ 12*s)
    (hf : f + 2*w ≤ 30*s + 5 + b) (hu : u + 1 ≤ f)
    (hq : 15*s-2+4+(2*(u+b)+2)/3 ≤ q+w) :
    u < q := by omega

theorem external (s w f b u r q : Nat) (hs : 1 ≤ s)
    (hf : f + 2*w ≤ 30*s + 1 + 2*b) (hu : u + r + 1 ≤ f)
    (hq : 15*s-2+3+b+(u+1)/2 ≤ q+w) :
    u+(r+1)/2 < q := by omega

theorem exception (u r m q : Nat)
    (hu : u+r ≤ 9) (hm : u+1 ≤ 2*m) (hq : 5 + m ≤ q) :
    u+(r+1)/2 < q := by omega

theorem initial (l n e w : Nat) (hl : l ≤ 4) (hn : n = l+1)
    (he : 2*l ≤ e) (hw : w ≤ 4+2*l) :
    w ≤ 12 ∧ 4*n ≤ e+12 := by omega

theorem grow (s w g h d w' g' : Nat) (hw : w ≤ 12*s)
    (hg : g ≤ 12*s) (hh : h ≤ g)
    (hw' : w' + d = w+2*h) (hg' : g' ≤ g+2*h) :
    w' ≤ 12*(3*s) ∧ g' ≤ 12*(3*s) ∧ h ≤ 12*s := by omega

theorem localStep (p v z t a : Nat)
    (hp : p ≤ 1) (hv : v ≤ 1) (ha : a ≤ 3)
    (h0 : z+t = 0 → p = 0 → a = 0)
    (h1 : z+t = 0 → v = 0 → a ≤ 2) :
    a ≤ 1+p+v+2*(z+t) := by omega

theorem propagate (s w w' h f f' b b' a a' d c : Nat)
    (hh : h ≤ 12*s) (hw : w' + d = w+2*h)
    (hf : f + 1 + 2*w ≤ 30*s + 2*a + b + c)
    (hf' : f' + b + 2*a ≤ f + b' + h + 2*(d+a')) :
    f' + 1 + 2*w' + 5*(12*s-h) ≤ 30*(3*s) + 2*a' + b' + c := by omega

theorem finalPrice (m b p w l t : Nat) (hm : p+b=m)
    (hc : t+2*l ≤ b+3*p+w) :
    t+2*(l+b) ≤ 3*m+w := by omega

#print axioms internal
#print axioms external
#print axioms exception
#print axioms initial
#print axioms grow
#print axioms localStep
#print axioms propagate
#print axioms finalPrice
end Books
