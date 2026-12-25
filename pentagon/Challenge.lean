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
-- Delete
open Lean.Grind Cuts Farey Sieve
open scoped Classical
namespace Delete
variable {R : Type} [Field R]
def transversal (X : List (Frame R)) :=
  ∀ v : Frame R, total X (fun w => hit (v == w)) = 1
def invariant (f : Frame R → Int) := ∀ v w : Frame R, same v.x w.x → f v = f w
variable {M : Type}
end Delete
end
section
-- Mobius
open Sieve
open scoped Classical
namespace Mobius
variable {V A : Type}
abbrev Part (V : Type) := List (List V)
def attach (x : V) : Part V → List (Part V)
  | [] => []
  | b::r => ((x::b)::r)::(attach x r).map (b::·)
def partitions : List V → List (Part V)
  | [] => [[]]
  | x::s => (partitions s).flatMap fun p => ([x]::p)::attach x p
def fact : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat)*fact n
def weight (n : Nat) : Int := (-1 : Int)^(n-1)*fact (n-1)
def mu : Part V → Int
  | [] => 1
  | b::q => weight b.length*mu q
def mono (f : V → A) (b : List V) := ∀ x ∈ b, ∀ y ∈ b, f x=f y
def respects (f : V → A) (p : Part V) := ∀ b ∈ p, mono f b
noncomputable def score (f : V → A) (p : Part V) :=
  if respects f p then mu p else 0
noncomputable def matchesAt (f : V → A) (x : V) (b : List V) :=
  total b fun y => hit (decide (f y=f x))
noncomputable def block (f : V → A) (b : List V) :=
  if mono f b then weight b.length else 0
noncomputable def remove (x : V) (p : Part V) :=
  p.flatMap fun b => if x ∈ b then (if b.tail=[] then [] else [b.tail]) else [b]
def relation (p : Part V) (x y : V) := ∃ b ∈ p, x ∈ b ∧ y ∈ b
open Lean.Grind Farey Cuts
variable {R : Type} [Field R]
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
-- Anchors
open Lean.Grind Cuts Arcs Labelled Strata Sieve Frieze
open scoped Classical
namespace Anchors
variable {R : Type} [CommRing R]
def shift (w : List R) := w.drop 1 ++ w.take 1
def unshift (w : List R) := w.drop (w.length-1) ++ w.take (w.length-1)
def path (P : Mat R) : List R → List (R × R)
  | [] => []
  | x::t => top (nextFrame P x)::path (nextFrame P x) t
def route (P : Mat R) (w : List R) := path P (shift w)
def edgeAt (P : Mat R) (z : List (R × R)) (d : Nat × Nat) :=
  sign (cross (bot (lastFrame P (z.take d.1))) (top (lastFrame P (z.take (d.2-1)))))
variable {p : Nat} [NeZero p]
abbrev D := Nat × Nat
def admissible (n : Nat) (s : List D) := ∀ d ∈ s, diagonal n d.1 d.2
noncomputable def fixed (n : Nat) (s : List D) (P : Mat (Fin p)) : Int :=
  (((solutions p n).map (route P)).filter (fun z => s.all (fun d => decide (edgeAt P z d)))).length
noncomputable def hom (E : List (Mat (Fin p))) (n : Nat) (s : List D) :=
  total E (fixed n s)
end Anchors
end
section
-- Directed
open Lean.Grind Cuts Strata Sieve Farey Delete
open scoped Classical
namespace Directed
variable {R : Type} [Field R]
def basis (v : Frame R) (t : R) : Mat R :=
  ⟨(stepV v t).x.1,(stepV v t).x.2,v.x.1,v.x.2⟩
def table (l : List R) (X : List (Frame R)) :=
  (cart X l).map fun z => basis z.1 z.2
noncomputable def weight (v w : Frame R) (P : Mat R) :=
  hit (decide (same v.x (bot P))) * hit (decide (same (top P) w.x))
end Directed
end
section
-- Residues
open Lean.Grind Strata Cuts Sieve
open scoped Classical
namespace Residues
variable {p : Nat} [NeZero p]
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
theorem inverse_exists (hp : prime p) (a : Fin p) (h : a≠0) : ∃ b : Fin p, a*b=1 := by sorry
noncomputable def inv (hp : prime p) (a : Fin p) : Fin p :=
  if h : a=0 then 0 else Classical.choose (inverse_exists hp a h)
noncomputable def power (hp : prime p) (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => inv hp (a ^ (n+1))
def ordered (E : List (Mat (Fin p))) :=
  (∀ Q ∈ E, oriented Q) ∧ (∀ v w : Fin p × Fin p, v ≠ (0,0) → w ≠ (0,0) →
    total E (fun Q =>
      hit (decide (same v (bot Q))) * hit (decide (same (top Q) w))) =
      hit (decide (sign (cross v w)))) ∧
    2*(E.length : Int) = p*((p : Int)^2-1)
open Anchors Labelled Diagonals
end Residues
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
variable {p : Nat} [NeZero p]
def accept (b : List (Fin p)) := decide (K b = 1 ∨ K b = -1)
def middles (p : Nat) [NeZero p] (k : Nat) := (words p k).filter accept
end Completion
end
section
-- Five
open Cuts Strata Diagonals Sieve Arcs Labelled
open scoped Classical
namespace Five
variable {p : Nat} [NeZero p]
abbrev Bits := Bool × Bool × Bool × Bool × Bool
abbrev Chord := Nat × Nat
def pick (s : List Chord) : Bits :=
  (s.contains (1,4),s.contains (0,2),s.contains (1,3),s.contains (2,4),s.contains (0,3))
def fits (q : Bits) (a b c d e : Fin p) : Bool :=
  (!q.1 || decide (a=1 ∨ a= -1)) &&
  (!q.2.1 || decide (b=1 ∨ b= -1)) &&
  (!q.2.2.1 || decide (c=1 ∨ c= -1)) &&
  (!q.2.2.2.1 || decide (d=1 ∨ d= -1)) &&
  (!q.2.2.2.2 || decide (e=1 ∨ e= -1))
def check (q : Bits) : List (Fin p) → Bool
  | [a,b,c,d,e] => fits q a b c d e
  | _ => false
noncomputable def count (p : Nat) [NeZero p] (q : Bits) : Int :=
  ((solutions p 5).filter (check q)).length
omit [NeZero p] in
theorem shape (w : List (Fin p)) (h : w.length=5) : ∃ a b c d e, w=[a,b,c,d,e] := by sorry
theorem pair (a b c d e : Fin p) (h : solution [a,b,c,d,e]) : sign (K [b,c]) ↔ sign e := by sorry
theorem flags (a b c d e : Fin p) (h : solution [a,b,c,d,e]) (s : List Chord) (m : s ∈ subsets (testList 5)) : s.all (flag [a,b,c,d,e]) = fits (pick s) a b c d e := by sorry
theorem convert (p : Nat) [NeZero p] (s : List Chord) (m : s ∈ subsets (testList 5)) : allow p 5 s = count p (pick s) := by sorry
def turn (q : Bits) : Bits := (q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2,q.1)
theorem cyclic (p : Nat) [NeZero p] (q : Bits) : count p (turn q) = count p q := by sorry
def a1 : Bits := (true,false,false,false,false)
def a2 : Bits := (true,true,false,false,false)
def a3 : Bits := (true,false,true,false,false)
def a4 : Bits := (true,true,true,false,false)
def a5 : Bits := (true,true,false,true,false)
def a6 : Bits := (true,true,true,true,false)
def a7 : Bits := (true,true,true,true,true)
def orbit (q : Bits) (t : Int) :=
  [(q,t),(turn q,t),(turn (turn q),t),(turn (turn (turn q)),t),(turn (turn (turn (turn q))),t)]
def table := [(pick [],1)] ++ orbit a1 (-1) ++ orbit a2 1 ++ orbit a3 1 ++
  orbit a4 (-1) ++ orbit a5 (-1) ++ orbit a6 1 ++ [(a7,-1)]
def mark (s : List Chord) := (pick s,alt s)
theorem orbits : ((subsets (testList 5)).map mark).Perm table := by sorry
def numerical (p : Nat) [NeZero p] (q : Bits) : Int :=
  ((words p 5).filter (fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a) && check q w)).length
theorem computable_count (p : Nat) [NeZero p] (q : Bits) : count p q = numerical p q := by sorry
theorem binary : (solutions 2 5).length = 5 ∧ count 2 (pick [])=5 ∧ count 2 a1=3 ∧ count 2 a2=2 ∧ count 2 a3=1 ∧ count 2 a4=1 ∧ count 2 a5=0 ∧ count 2 a6=0 ∧ count 2 a7=0 := by sorry
theorem small : count 3 a1=14 ∧ count 3 a2=10 ∧ count 3 a3=8 ∧ count 3 a4=6 ∧ count 3 a5=4 ∧ count 3 a6=2 ∧ count 3 a7=0 := by sorry
theorem group (F : Bits → Int → Int) (rot : ∀ q t, F (turn q) t = F q t) : total (subsets (testList 5)) (fun s => F (pick s) (alt s)) = F (pick []) 1 + 5*F a1 (-1) + 5*F a2 1 + 5*F a3 1 + 5*F a4 (-1) + 5*F a5 (-1) + 5*F a6 1 + F a7 (-1) := by sorry
theorem rows (p : Nat) [NeZero p] (odd : p%2=1) : (((solutions p 5).filter rr).length : Int) = 5*count p a1-5*count p a2-5*count p a3+5*count p a4+5*count p a5-5*count p a6+count p a7 ∧ (((solutions (2*p) 5).filter (oc p)).length : Int) = 10*count p a1-15*count p a2-20*count p a3+20*count p a4+25*count p a5-25*count p a6+5*count p a7 := by sorry
end Five
end
section
-- Pent
open Lean.Grind Cuts Strata Sieve Five Residues
open scoped Classical
namespace Pent
variable {p : Nat} [NeZero p]
theorem triple (a b c : Fin p) : K [a,b,c] = (a*b-1)*c-a ∧ Completion.wrap [a,b,c] = [K [a,b,c]*(b*c-1),a,b,c,K [a,b,c]*(a*b-1)] := by sorry
theorem middle (a b c d e : Fin p) : solution [a,b,c,d,e] ↔ sign (K [a,b,c]) ∧ d=K [a,b,c]*(a*b-1) ∧ e=K [a,b,c]*(b*c-1) := by sorry
abbrev Pt (p : Nat) := Fin p × Fin p
abbrev Param (p : Nat) := Fin p × Pt p
def word (r : Param p) : List (Fin p) :=
  let (t,x,y) := r
  let u := x*y-1
  [t*u,t*u*(1+y),t*x,t*y,t*u*(1+x)]
def allowed (q : Bits) (x y : Fin p) :=
  (x*y=0 ∨ x*y=2) ∧
  (q.2.1 → sign (1+y)) ∧ (q.2.2.1 → sign x) ∧ (q.2.2.2.1 → sign y) ∧
  (q.2.2.2.2 → sign (1+x))
theorem forward (t x y : Fin p) (ht : sign t) (hu : x*y=0 ∨ x*y=2) : solution (word (t,x,y)) ∧ K [t*(x*y-1),t*(x*y-1)*(1+y),t*x]=t := by sorry
theorem backward (a b c d e : Fin p) (h : solution [a,b,c,d,e]) (ha : sign a) :
    let t := K [a,b,c]
    let x := t*c
    let y := t*d
    sign t ∧ (x*y=0 ∨ x*y=2) ∧ word (t,x,y) = [a,b,c,d,e] := by sorry
theorem signed_mul (t z : Fin p) (h : sign t) : sign (t*z) ↔ sign z := by sorry
theorem compatible (t x y : Fin p) (ht : sign t) (hu : x*y=0 ∨ x*y=2) (q : Bits) : check q (word (t,x,y)) ↔ allowed q x y := by sorry
theorem inject (t x y s z v : Fin p) (ht : sign t) (hu : x*y=0 ∨ x*y=2) (hs : sign s) (hv : z*v=0 ∨ z*v=2) (e : word (t,x,y)=word (s,z,v)) : (t,x,y)=(s,z,v) := by sorry
noncomputable def pts (p : Nat) [NeZero p] (q : Bits) :=
  (cart (List.finRange p) (List.finRange p)).filter fun z => decide (allowed q z.1 z.2)
theorem pts_spec (q : Bits) (x y : Fin p) : (x,y) ∈ pts p q ↔ allowed q x y := by sorry
theorem pts_nd (p : Nat) [NeZero p] (q : Bits) : (pts p q).Nodup := by sorry
theorem biject (q : Bits) (qa : q.1) (ne : (1:Fin p) ≠ -1) : ((cart [1,-1] (pts p q)).map word).Perm ((solutions p 5).filter (check q)) := by sorry
theorem twice (q : Bits) (qa : q.1) (ne : (1:Fin p) ≠ -1) : count p q = 2*((pts p q).length : Int) := by sorry
end Pent
end
section
-- Factors
open Lean.Grind Cuts Strata Sieve Five Residues Pent
open scoped Classical
namespace Factors
variable {p : Nat} [NeZero p]
theorem two (big : 5≤p) : (2:Fin p) ≠ 0 := by sorry
theorem three (big : 5≤p) : (3:Fin p) ≠ 0 := by sorry
theorem distinct (big : 5≤p) : (1:Fin p)≠ -1 := by sorry
theorem divide (hp : prime p) (x y a : Fin p) (h : x≠0) : x*y=a ↔ y=inv hp x*a := by sorry
theorem split_zero (hp : prime p) (x y : Fin p) (h : x*y=0) : x=0 ∨ y=0 := by sorry
def nz (p : Nat) [NeZero p] := (List.finRange p).erase 0
noncomputable def pairs (p : Nat) [NeZero p] (hp : prime p) : List (Pt p) :=
  (List.finRange p).map (fun y => (0,y)) ++
  (nz p).map (fun x => (x,0)) ++ (nz p).map (fun x => (x,inv hp x*2))
theorem nz_mem (x : Fin p) : x ∈ nz p ↔ x≠0 := by sorry
theorem perms (q : Bits) (l : List (Pt p)) (nd : l.Nodup) (h : ∀ x y, (x,y) ∈ l ↔ allowed q x y) : (pts p q).Perm l := by sorry
theorem pairs_nd (hp : prime p) (big : 5≤p) : (pairs p hp).Nodup := by sorry
theorem single (hp : prime p) (big : 5≤p) : count p a1 = 6*(p:Int)-4 := by sorry
def adj (p : Nat) [NeZero p] : List (Pt p) :=
  (List.finRange p).map (fun x => (x,0)) ++ [(0,-2),(-1,-2)]
theorem adjacent (hp : prime p) (big : 5≤p) : count p a2 = 2*(p:Int)+4 := by sorry
theorem apart (hp : prime p) (big : 5≤p) : count p a3 = 8 := by sorry
theorem consecutive (hp : prime p) (big : 5≤p) : count p a4 = 6 := by sorry
theorem impossible (hp : prime p) (big : 5≤p) (q : Bits) (a : q.1) (b : q.2.1) (d : q.2.2.2.1) : count p q=0 := by sorry
def k4 (p : Nat) : Int := if p=3 then 2 else 0
theorem seven (hp : prime p) (odd : p%2=1) : count p a1 = 6*(p:Int)-4 ∧ count p a2 = 2*(p:Int)+4 ∧ count p a3 = 8 ∧ count p a4 = 6 ∧ count p a5 = 2*k4 p ∧ count p a6 = k4 p ∧ count p a7 = 0 := by sorry
theorem pentagon (hp : prime p) (odd : p%2=1) : (((solutions p 5).filter rr).length : Int) = 20*(p:Int)-50+5*k4 p ∧ (((solutions (2*p) 5).filter (oc p)).length : Int) = 30*(p:Int)-140+25*k4 p := by sorry
end Factors
end
section
-- PentTable
open Lean.Grind Cuts Strata Diagonals Sieve Arcs Labelled Five Pent Factors Residues Anchors
open scoped Classical
namespace PentTable
variable {p : Nat} [NeZero p]
def both (w : List (Fin p)) : Bool :=
  match w with
  | [b,c] => decide ((b=1 ∨ b= -1) ∧ (c=1 ∨ c= -1))
  | _ => false
theorem complete : allow p 4 (testList 4) = ((Completion.middles p 2).filter both).length := by sorry
theorem at_three : (((Completion.middles 3 2).filter both).length : Int)=k4 3 := by sorry
theorem clique (hp : prime p) (odd : p%2=1) : allow p 4 (testList 4) = k4 p := by sorry
theorem simple (hp : prime p) (x y : Fin p × Fin p) (h : sign (cross x y)) : ¬same x y := by sorry
theorem normalized (hp : prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), ordered E ∧ hom E 4 (testList 4) = (E.length:Int)*k4 p ∧ ∀ s ∈ subsets (testList 5), hom E 5 s = (E.length:Int)*count p (pick s) := by sorry
def unsorted (s : List Chord) : List Nat :=
  (List.range 5).map fun i => 2+(s.filter fun d => d.1==i || d.2==i).length
def degree (s : List Chord) : List Nat :=
  let ds := unsorted s
  List.replicate (ds.count 2) 2 ++ List.replicate (ds.count 3) 3 ++ List.replicate (ds.count 4) 4
def edgesOf (q : Bits) : List Chord :=
  ([(q.1,(1,4)),(q.2.1,(0,2)),(q.2.2.1,(1,3)),(q.2.2.2.1,(2,4)),(q.2.2.2.2,(0,3))]
    : List (Bool × Chord)).filterMap fun d => if d.1 then some d.2 else none
theorem coordinates : (subsets (testList 5)).all (fun s => decide ((edgesOf (pick s)).Perm s ∧ degree (edgesOf (pick s))=degree s ∧ (degree s).Perm (unsorted s))) := by sorry
def shapeCode (t : Bits × Int) := (degree (edgesOf t.1), t.2)
theorem sequences : table.map shapeCode = [([2,2,2,2,2],1)] ++ List.replicate 5 ([2,2,2,3,3],-1) ++ List.replicate 5 ([2,3,3,3,3],1) ++ List.replicate 5 ([2,2,3,3,4],1) ++ List.replicate 5 ([3,3,3,3,4],-1) ++ List.replicate 5 ([2,3,3,4,4],-1) ++ List.replicate 5 ([3,3,4,4,4],1) ++ [([4,4,4,4,4],-1)] := by sorry
theorem repeats (q : Bits) (t : Int) (p : Nat) [NeZero p] : (orbit q t).map (fun a => count p a.1) = List.replicate 5 (count p q) := by sorry
theorem columns (hp : prime p) (odd : p%2=1) : table.tail.map (fun a => count p a.1) = List.replicate 5 (6*(p:Int)-4) ++ List.replicate 5 (2*(p:Int)+4) ++ List.replicate 5 8 ++ List.replicate 5 6 ++ List.replicate 5 (2*k4 p) ++ List.replicate 5 (k4 p) ++ [0] ∧ table.tail.map (fun a => count 2 a.1) = List.replicate 5 3 ++ List.replicate 5 2 ++ List.replicate 5 1 ++ List.replicate 5 1 ++ List.replicate 5 0 ++ List.replicate 5 0 ++ [0] := by sorry
theorem original (hp : prime p) (odd : p%2=1) :
    let A := allow p 4 (testList 4)
    (A = if p=3 then 2 else 0) ∧
    (((solutions p 5).filter rr).length:Int) = 20*(p:Int)-50+5*A ∧
    (((solutions (2*p) 5).filter (oc p)).length:Int) = 30*(p:Int)-140+25*A := by sorry
end PentTable
end
