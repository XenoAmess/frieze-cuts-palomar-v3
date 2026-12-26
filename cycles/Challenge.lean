module
public import Std
@[expose] public section
open Lean.Grind
open scoped Classical
section
namespace Cuts
variable {R : Type} [CommRing R]
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
def mul (P Q : Mat R) : Mat R :=
  ⟨P.a*Q.a+P.b*Q.c, P.a*Q.b+P.b*Q.d, P.c*Q.a+P.d*Q.c, P.c*Q.b+P.d*Q.d⟩
def step (x : R) : Mat R := ⟨x,-1,1,0⟩
def scalar (x : R) : Mat R := ⟨x,0,0,x⟩
def sign (x : R) := x = 1 ∨ x = -1
def M : List R → Mat R
  | [] => scalar 1
  | x::t => mul (M t) (step x)
def K (w : List R) := (M w).a
def solution (w : List R) := ∃ s, sign s ∧ M w = scalar s
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
end Cuts
end
section
namespace Cuts
open scoped Fin.IntCast
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
end Cuts
end
section
namespace Cuts
variable {R : Type} [CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
end Cuts
end
section
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
end Cuts
end
section
namespace Sieve
variable {α : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
end Sieve
end
section
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
end Mixing
end
section
open Cuts
namespace Strata
variable {X Y : Type}
variable {p : Nat} [NeZero p]
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
end Strata
end
section
open Cuts
namespace Cuts
variable {R : Type} [CommRing R]
def oriented (P : Mat R) := cross (bot P) (top P) = 1
end Cuts
end
section
open Cuts
namespace Embeddings
variable {R : Type} [CommRing R]
abbrev V (R : Type) := R × R
def edge (u v : V R) := sign (cross u v)
end Embeddings
end
section
open Cuts Embeddings
namespace Wheel
variable {R : Type} [CommRing R]
def ray (P : Mat R) (x : R) : V R := (P.a+x*P.c,P.b+x*P.d)
end Wheel
end
section
namespace FieldWords
variable {R : Type}
def words (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => (Strata.cart l (words l n)).map (fun a => a.1::a.2)
end FieldWords
end
section
-- Cosets
open Lean.Grind Cuts
open scoped Classical
namespace Cosets
variable {R : Type} [Field R]
def walk (t : R) (i : Nat) := t+(OfNat.ofNat i : R)
def cycle (p : Nat) (t : R) := (List.range p).map (walk t)
theorem join (t : R) (i j : Nat) : walk (walk t i) j=walk t (i+j) := by sorry
theorem zero (t : R) : walk t 0=t := by sorry
variable (p : Nat) [IsCharP R p]
theorem period (t : R) (i j : Nat) : walk t i=walk t j ↔ i%p=j%p := by sorry
theorem inject (t : R) : (cycle p t).Nodup := by sorry
theorem inside (pos : 0<p) (t : R) (i : Nat) : walk t i ∈ cycle p t := by sorry
theorem backward (pos : 0<p) (x : R) (i : Nat) : walk (walk x i) (p-i%p)=x := by sorry
theorem partition (pos : 0<p) (s : List R) (nd : s.Nodup) (closed : ∀ t ∈ s, ∀ i, walk t i ∈ s) : ∃ a : List R, (a.flatMap (cycle p)).Perm s := by sorry
theorem count (pos : 0<p) (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) : ∃ a : List R, (a.flatMap (cycle p)).Perm L ∧ a.length=L.length/p := by sorry
end Cosets
end
section
-- HubCycles
open Lean.Grind Cuts Embeddings Wheel Cosets
namespace HubCycles
variable {R : Type} [Field R]
theorem chart (P : Mat R) (h : oriented P) : (∀ v, edge (bot P) v ↔ ∃ x, same v (ray P x)) ∧ (∀ x y, same (ray P x) (ray P y) ↔ x=y) ∧ (∀ x y, edge (ray P x) (ray P y) ↔ walk x 1=y ∨ walk y 1=x) := by sorry
variable (p : Nat) [IsCharP R p]
theorem rim (pos : 0<p) (P : Mat R) (h : oriented P) (t u : R) (i : Nat) : edge (ray P (walk t i)) (ray P u) ↔ u=walk t (i+1) ∨ u=walk t (i+(p-1)) := by sorry
theorem consecutive (P : Mat R) (h : oriented P) (t : R) (i j : Nat) : edge (ray P (walk t i)) (ray P (walk t j)) ↔ (i+1)%p=j%p ∨ (j+1)%p=i%p := by sorry
def step (t : R) (b : Bool) := if b then t+1 else t-1
def finish (t : R) : List Bool → R
  | [] => t
  | b::l => finish (step t b) l
theorem balance (t : R) (l : List Bool) : walk (finish t l) (l.filter (!·)).length=walk t (l.filter id).length := by sorry
theorem closes (big : 7≤p) (t : R) (l : List Bool) (four : l.length=4) : finish t l=t ↔ (l.filter id).length=2 ∧ (l.filter (!·)).length=2 := by sorry
def signs := FieldWords.words [true,false] 4
theorem signs_exact : signs.Nodup ∧ ∀ l, l ∈ signs ↔ l.length=4 := by sorry
open scoped Classical
noncomputable def closed (t : R) := signs.filter (fun l => decide (finish t l=t))
theorem six (big : 7≤p) (t : R) : (closed t).length=6 := by sorry
end HubCycles
end
section
-- FieldCycles
open Lean.Grind Cuts Embeddings Wheel Cosets HubCycles
namespace FieldCycles
variable {R : Type} [Field R]
def embed (R : Type) [Field R] {p : Nat} (i : Fin p) : R := OfNat.ofNat i.val
variable (p : Nat) [IsCharP R p]
theorem additive (x y : Fin p) : embed R (x+y) = embed R x + embed R y := by sorry
theorem multiply (x y : Fin p) : embed R (x*y) = embed R x * embed R y := by sorry
theorem faithful (x y : Fin p) : embed R x = embed R y ↔ x=y := by sorry
omit [IsCharP R p] in
theorem side (t x : R) : x ∈ Cosets.cycle p t ↔ ∃ i : Fin p, x=t+embed R i := by sorry
theorem uniqueSign (big : 7≤p) (P : Mat R) (h : oriented P) (x y : R) : edge (ray P x) (ray P y) ↔ ∃ b : Bool, step x b=y ∧ ∀ c, step x c=y → c=b := by sorry
theorem original (big : 7≤p) (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (P : Mat R) (h : oriented P) : (∀ x y : Fin p, (embed R x=embed R y ↔ x=y) ∧ embed R (x+y)=embed R x+embed R y ∧ embed R (x*y)=embed R x*embed R y) ∧ (∀ v, edge (bot P) v ↔ ∃ x, same v (ray P x)) ∧ (∀ x y, same (ray P x) (ray P y) ↔ x=y) ∧ (∃ a : List R, (a.flatMap (Cosets.cycle p)).Perm L ∧ a.length=L.length/p) ∧ (∀ t : R, (Cosets.cycle p t).length=p ∧ (Cosets.cycle p t).Nodup ∧ ∀ x, x ∈ Cosets.cycle p t ↔ ∃ i : Fin p, x=t+embed R i) ∧ (∀ t i j, edge (ray P (walk t i)) (ray P (walk t j)) ↔ (i+1)%p=j%p ∨ (j+1)%p=i%p) ∧ (∀ t u i, edge (ray P (walk t i)) (ray P u) ↔ u=walk t (i+1) ∨ u=walk t (i+(p-1))) ∧ (∀ x y, edge (ray P x) (ray P y) ↔ ∃ b : Bool, step x b=y ∧ ∀ c, step x c=y → c=b) ∧ signs.Nodup ∧ (∀ l, l ∈ signs ↔ l.length=4) ∧ (∀ t : R, ∀ l ∈ signs, finish t l=t ↔ (l.filter id).length=2 ∧ (l.filter (!·)).length=2) ∧ (∀ t : R, (closed t).length=6) := by sorry
end FieldCycles
end
