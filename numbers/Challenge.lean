module
public import Std
@[expose] public section
section
-- Cuts
open Lean.Grind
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
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
end Cuts
end
section
-- Projection
open Lean.Grind
namespace Cuts
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
def liftMat (m : Nat) [NeZero m] (P : Mat Int) : Mat (Fin m) :=
  ⟨IntCast.intCast P.a, IntCast.intCast P.b, IntCast.intCast P.c, IntCast.intCast P.d⟩
end Cuts
end
section
-- Geometry
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def cross (x y : R × R) := x.1*y.2-x.2*y.1
def top (P : Mat R) := (P.a,P.b)
def bot (P : Mat R) := (P.c,P.d)
def oriented (P : Mat R) := cross (bot P) (top P) = 1
end Cuts
end
section
-- Walk
open Lean.Grind
namespace Cuts
variable {R : Type} [CommRing R]
def flip (z : R × R) := (-z.1,-z.2)
def same (v w : R × R) := v = w ∨ v = flip w
def agrees (P Q : Mat R) := same (top P) (top Q) ∧ same (bot P) (bot Q)
def appendV (P : Mat R) (z : R × R) : Mat R := ⟨z.1,z.2,P.a,P.b⟩
def nextFrame (P : Mat R) (x : R) := mul (step x) P
def walks (P : Mat R) : List (R × R) → Prop
  | [] => True
  | z :: zs => sign (cross (top P) z) ∧ walks (appendV P z) zs
def lastFrame (P : Mat R) : List (R × R) → Mat R
  | [] => P
  | z :: zs => lastFrame (appendV P z) zs
def closed (P : Mat R) (zs : List (R × R)) :=
  walks P zs ∧ agrees (lastFrame P zs) P
def follows (P : Mat R) : List R → List (R × R) → Prop
  | [], [] => True
  | x :: xs, z :: zs => same (top (nextFrame P x)) z ∧ follows (nextFrame P x) xs zs
  | _, _ => False
def equiv : List (R × R) → List (R × R) → Prop
  | [], [] => True
  | z :: zs, v :: vs => same z v ∧ equiv zs vs
  | _, _ => False
end Cuts
end
section
-- Sieve
namespace Sieve
variable {α β D : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
def subsets : List D → List (List D)
  | [] => [[]]
  | x :: t => subsets t ++ (subsets t).map (x :: ·)
def alt (s : List D) : Int := (-1 : Int)^s.length
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
end Sieve
end
section
-- Mixing
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
structure Laws [BEq X] (N : X → List X) (e d : X → X → Bool) (p : Int) : Prop where
  degree : ∀ x, ((N x).length : Int) = p
  common : ∀ x y, walks N e y 1 x =
    p * hit (x == y) + 2*(1-hit (d x y))
  lines : ∀ x y, total (N x) (fun z => hit (d z y)) = 1-hit (d x y)
  single : ∀ x y, total (N x) (fun z => hit (z == y)) = hit (e x y)
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
variable [BEq X] (h : Laws N e d p)
include h
end Mixing
end
section
-- Farey
open Lean.Grind Cuts Sieve
open scoped Classical
namespace Farey
variable {R : Type} [Field R]
structure Frame (R : Type) [Field R] where
  x : R × R
  u : R × R
  det : cross x u = 1
noncomputable instance : BEq (Frame R) := ⟨fun v w => decide (same v.x w.x)⟩
noncomputable def edge (v w : Frame R) := decide (sign (cross v.x w.x))
noncomputable def line (v w : Frame R) := decide (cross v.x w.x = 0)
theorem stepDet (v : Frame R) (t : R) : cross (v.u.1+t*v.x.1,v.u.2+t*v.x.2) (Cuts.flip v.x) = 1 := by sorry
def stepV (v : Frame R) (t : R) : Frame R :=
  ⟨(v.u.1+t*v.x.1,v.u.2+t*v.x.2), Cuts.flip v.x, stepDet v t⟩
def nb (l : List R) (v : Frame R) := l.map (stepV v)
end Farey
end
section
-- Profiles
open Sieve Cuts
namespace Profiles
abbrev D := Bool × Nat × Nat
def tests (n : Nat) : List D :=
  [false,true].flatMap fun b =>
    (List.range (n+1)).flatMap fun k => (List.range (n+1)).map fun r => (b,k,r)
def profile (m : Nat) [NeZero m] (w : List Int) (d : D) : Bool :=
  let v := red m w
  let x := K ((turn v d.1 d.2.1).drop (v.length-d.2.2))
  decide (1 ≤ d.2.2 ∧ d.2.2+3 ≤ v.length ∧ (x = 1 ∨ x = -1))
end Profiles
end
section
-- Frieze
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
end Frieze
end
section
-- Strata
open Lean.Grind Cuts
open scoped Classical
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
variable {p : Nat} [NeZero p]
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
end Strata
end
section
-- Binary
open Lean.Grind Cuts Strata
open scoped Classical
namespace Binary
abbrev B := Mat (Fin 2)
def I : B := scalar 1
def J : B := step 0
def K : B := step 1
def L : B := mul J K
def Q : B := mul K J
def W : B := mul K K
noncomputable def paths (n : Nat) (P : B) : Int :=
  ((words 2 n).filter (fun w => decide (mul (M w) P = I))).length
end Binary
end
section
-- Diagonals
open Strata Frieze Sieve
namespace Diagonals
def gaps : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => gaps n ++ (List.range (n-1)).map (fun i => (i,n))
def testList (n : Nat) :=
  gaps (n-1) ++ (List.range (n-3)).map (fun i => (i+1,n-1))
def checks (n : Nat) := (subsets (testList n)).erase []
end Diagonals
end
section
-- Mobius
open Sieve
namespace Mobius
end Mobius
end
section
-- Arcs
open Cuts Lean.Grind Frieze Diagonals Sieve
open scoped Classical
namespace Arcs
variable {R : Type} [CommRing R]
def reflect (P : Mat R) : Mat R := ⟨P.a,-P.c,-P.b,P.d⟩
def inner (w : List R) :=
  ∃ a u b : List R, w=a++u++b ∧ 1≤a.length ∧ 1≤b.length ∧
      3≤a.length+b.length ∧ 1≤u.length ∧ sign (K u)
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
open Strata
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
end Arcs
end
section
-- Labelled
open Cuts Sieve Arcs Diagonals Strata
open scoped Classical
namespace Labelled
variable {p : Nat} [NeZero p]
noncomputable def allow (p : Nat) [NeZero p] (n : Nat) (s : List (Nat × Nat)) :=
  total (solutions p n) (fun w => hit (s.all (flag w)))
end Labelled
end
section
-- Completion
open Lean.Grind Cuts Strata
open scoped Classical
namespace Completion
variable {R : Type} [CommRing R]
def wrap (b : List R) : List R :=
  let t := M b
  (-(t.a*t.b)) :: (b++[t.a*t.c])
theorem ends (b : List R) (x y : R) (h : solution (x::(b++[y]))) : wrap b = x::(b++[y]) := by sorry
theorem success (b : List R) : solution (wrap b) ↔ sign (K b) := by sorry
theorem inject (a b : List R) (e : wrap a = wrap b) : a=b := by sorry
theorem length (b : List R) : (wrap b).length=b.length+2 := by sorry
variable {p : Nat} [NeZero p]
def accept (b : List (Fin p)) := decide (K b = 1 ∨ K b = -1)
def middles (p : Nat) [NeZero p] (k : Nat) := (words p k).filter accept
theorem bijection (p : Nat) [NeZero p] (k : Nat) : ((middles p k).map wrap).Perm (solutions p (k+2)) := by sorry
theorem interior (b : List R) (i j : Nat) (h : Frieze.diagonal (b.length+2) i j) : Arcs.middle (wrap b) (i,j) = (b.drop i).take (j-i-1) := by sorry
end Completion
end
section
-- Masks
open Cuts Strata Completion Diagonals Arcs Sieve
open scoped Classical
namespace Masks
abbrev D := Nat × Nat
def pack (f : D → Bool) : List D → Nat
  | [] => 0
  | d::ds => 2*pack f ds + (if f d then 1 else 0)
theorem zero (f : D → Bool) (ds : List D) : pack f ds = 0 ↔ ds.any f = false := by sorry
theorem pair_bit (x y : Nat) (a b : Bool) :
    let u := 2*x + (if a then 1 else 0)
    let v := 2*y + (if b then 1 else 0)
    (u &&& v) = 0 ↔ (a && b) = false ∧ (x &&& y) = 0 := by sorry
theorem common (f g : D → Bool) (ds : List D) : (pack f ds &&& pack g ds) = 0 ↔ ds.any (fun d => f d && g d) = false := by sorry
variable {p : Nat} [NeZero p]
def code (k : Nat) (b : List (Fin p)) :=
  pack (fun d => accept ((b.drop d.1).take (d.2-d.1-1))) (testList (k+2))
def scan (p : Nat) [NeZero p] (k : Nat) :=
  (middles p k).map (code k)
def ways (A : List Nat) (b : Nat) :=
  if b=0 then 0 else (A.filter (fun a => (a &&& b) == 0)).length
def counts (A B : List Nat) :=
  (B.length,(B.filter (fun b => b != 0)).length,(B.map (ways A)).sum)
end Masks
end
section
-- Census
open Cuts Strata Arcs Completion Diagonals Masks Sieve Labelled
open scoped Classical
namespace Census
variable {p : Nat} [NeZero p]
noncomputable def mask (k : Nat) (w : List (Fin p)) := pack (flag w) (testList (k+2))
theorem agree (s : List D) (f g : D → Bool) (h : ∀ d ∈ s, f d = g d) : pack f s = pack g s := by sorry
theorem at_middle (k : Nat) (b : List (Fin p)) (hb : b ∈ middles p k) : mask k (wrap b) = code k b := by sorry
theorem enumeration (p k : Nat) [NeZero p] : ((solutions p (k+2)).map (mask k)).Perm (scan p k) := by sorry
theorem recorded (p k : Nat) [NeZero p] : ((scan p k).filter (fun b => b != 0)).length = ((solutions p (k+2)).filter rr).length := by sorry
theorem clash (d : List D) (u v : D → Bool) : obstruct d u v = hit ((pack v d != 0) && ((pack u d &&& pack v d) == 0)) := by sorry
theorem fibre (k : Nat) (v : List (Fin p)) : total (solutions 2 (k+2)) (fun w => obstruct (testList (k+2)) (flag w) (flag v)) = (ways (scan 2 k) (mask k v) : Int) := by sorry
theorem sum_cast (l : List Nat) : (l.sum : Int) = (l.map (fun x : Nat => (x : Int))).sum := by sorry
theorem paired (odd : p%2=1) (k : Nat) (hk : 3≤k) : ((scan p k).map (ways (scan 2 k))).sum = ((solutions (2*p) (k+2)).filter (oc p)).length := by sorry
noncomputable def raw (p : Nat) [NeZero p] (n : Nat) :=
  ((solutions p n).length,((solutions p n).filter rr).length,
    ((solutions (2*p) n).filter (oc p)).length)
theorem certified (odd : p%2=1) (k : Nat) (hk : 3≤k) : raw p (k+2) = counts (scan 2 k) (scan p k) := by sorry
end Census
end
section
-- SmallWords
open Strata Masks Census
open scoped Classical
namespace SmallWords
variable {p : Nat} [NeZero p]
noncomputable def irreducible (p : Nat) [NeZero p] (n : Nat) :=
  ((solutions (2*p) n).filter (fun w => !rr w)).length
theorem first_two (odd : p%2=1) (n : Nat) (hn : 5≤n) (t r o : Nat) (e : raw p n = (t,r,o)) : irreducible p n = (solutions 2 n).length*(t-r)+o := by sorry
theorem all_obstructed (odd : p%2=1) (n : Nat) (hn : 5≤n) (t o : Nat) (e : raw p n = (t,t,o)) : ∀ w ∈ solutions (2*p) n, rr w = false → oc p w = true := by sorry
theorem three_five : raw 3 5 = (20,20,0) := by sorry
theorem three_six : raw 3 6 = (61,61,3) := by sorry
theorem three_seven : raw 3 7 = (182,182,0) := by sorry
theorem five_five : raw 5 5 = (52,50,10) := by sorry
theorem five_six : raw 5 6 = (273,265,133) := by sorry
theorem five_seven : raw 5 7 = (1302,1302,406) := by sorry
theorem mod_ten : irreducible 5 5 = 20 ∧ ((solutions 10 5).filter (oc 5)).length = 10 ∧ irreducible 5 7 = 406 ∧ ((solutions 10 7).filter (oc 5)).length = 406 ∧ ∀ w ∈ solutions 10 7, rr w = false → oc 5 w = true := by sorry
end SmallWords
end
