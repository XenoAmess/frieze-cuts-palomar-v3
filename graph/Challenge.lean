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
-- Strata
open Lean.Grind Cuts
open scoped Classical
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
end Strata
end
section
-- Chromatic
open Strata
open scoped Classical
namespace Chromatic
abbrev C := Fin 3
def colours : List (C × C) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def rename (u : C × C) (c : C) : C :=
  if c=0 then u.1 else if c=1 then u.2 else 3-u.1-u.2
def inverse (u : C × C) (c : C) : C :=
  if c=u.1 then 0 else if c=u.2 then 1 else 2
theorem palette : colours.Nodup ∧ colours.length=6 ∧ (∀ a b : C, (a,b) ∈ colours ↔ a≠b) ∧ (∀ u : C × C, u ∈ colours → ∀ c : C, inverse u (rename u c) = c ∧ rename u (inverse u c) = c) := by sorry
variable {V : Type}
abbrev Graph (V : Type) := List (V × V)
def proper (G : Graph V) (f : V → C) := ∀ x y, (x,y) ∈ G → f x ≠ f y
def pinned (a b : V) (f : V → C) := f a = 0 ∧ f b = 1
def avoid (B : Graph V) (f : V → C) := ∀ x y, (x,y) ∈ B → f x = f y
def free (z : (C × C) × (V → C)) (x : V) := rename z.1 (z.2 x)
def rel (B : Graph V) (x y : V) := (x,y) ∈ B
def contracted (G B : Graph V) : Graph (Quot (rel B)) :=
  G.map fun e => (Quot.mk (rel B) e.1,Quot.mk (rel B) e.2)
def pull (B : Graph V) (f : Quot (rel B) → C) (v : V) := f (Quot.mk (rel B) v)
theorem descent (G B : Graph V) (f : Quot (rel B) → C) : proper (contracted G B) f ↔ proper G (pull B f) := by sorry
theorem chromatic (G B : Graph V) (a b : V) (e : (a,b) ∈ G) (A : List (V → C)) (ad : A.Nodup) (ha : ∀ f, f ∈ A ↔ proper G f ∧ pinned a b f) (Q : List (Quot (rel B) → C)) (qd : Q.Nodup) (hq : ∀ f, f ∈ Q ↔ proper (contracted G B) f) : Q.length = 6 * (A.filter fun f => decide (avoid B f)).length := by sorry
open Sieve
def different (f : V → C) (d : V × V) := decide (f d.1 ≠ f d.2)
theorem contribution (G D : Graph V) (s : V × V → Bool) (ne : D.any s) (a b : V) (e : (a,b) ∈ G) (A : List (V → C)) (ad : A.Nodup) (ha : ∀ f, f ∈ A ↔ proper G f ∧ pinned a b f) (Q : List (Quot (rel (D.filter s)) → C)) (qd : Q.Nodup) (hq : ∀ f, f ∈ Q ↔ proper (contracted G (D.filter s)) f) : 6 * total A (fun f => obstruct D (different f) s) = (Q.length : Int) := by sorry
theorem loop_zero (G B : Graph V) (x : Quot (rel B)) (loop : (x,x) ∈ contracted G B) (f : Quot (rel B) → C) : ¬proper (contracted G B) f := by sorry
end Chromatic
end
section
-- Delete
open Lean.Grind Cuts Farey Sieve
open scoped Classical
namespace Delete
variable {R : Type} [Field R]
def transversal (X : List (Frame R)) :=
  ∀ v : Frame R, total X (fun w => hit (v == w)) = 1
theorem same_iff (v z w : Frame R) (h : same v.x z.x) : same v.x w.x ↔ same z.x w.x := by sorry
theorem select_classes (L : List (Frame R)) : ∃ X : List (Frame R), ∀ v : Frame R, total X (fun w => hit (v == w)) = hit (L.any (fun w => v == w)) := by sorry
theorem transversal_exists (l : List R) (full : ∀ x, x ∈ l) : ∃ X : List (Frame R), transversal X := by sorry
theorem sym_edge (v w : Frame R) : edge v w = edge w v := by sorry
theorem sym_line (v w : Frame R) : line v w = line w v := by sorry
def invariant (f : Frame R → Int) := ∀ v w : Frame R, same v.x w.x → f v = f w
theorem adj_inv (w : Frame R) : invariant (fun v => hit (edge v w)) := by sorry
theorem line_inv (w : Frame R) : invariant (fun v => hit (line v w)) := by sorry
theorem measure (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (X : List (Frame R)) (hx : transversal X) (v : Frame R) (f : Frame R → Int) (hf : invariant f) : total X (fun w => hit (edge v w)*f w) = total (nb l v) f := by sorry
theorem degree (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (X : List (Frame R)) (hx : transversal X) (v : Frame R) : total X (fun w => hit (edge v w)) = (l.length : Int) := by sorry
theorem twice (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (X : List (Frame R)) (hx : transversal X) (f : Frame R → Int) (hf : invariant f) : total X (fun v => total (nb l v) f) = (l.length : Int)*total X f := by sorry
theorem sizes (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X) (w : Frame R) :
    let p : Int := l.length
    2*(X.length : Int) = p^2-1 ∧
    2*total X (fun v => hit (line v w)) = p-1 := by sorry
theorem parallel (v z w : Frame R) (h : line z v) : line z w = line v w := by sorry
theorem two_lines (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X) (v w : Frame R) : 2*total X (fun z => hit (line z v)*hit (line z w)) = (l.length-1 : Int)*hit (line v w) := by sorry
variable {M : Type}
theorem deletion (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X)
    (r : List M) (a b : M → Frame R) :
    let p : Int := l.length
    let Y : Int := r.length
    let Z := total r (fun f => hit (line (a f) (b f)))
    let W := total r (fun f => hit (a f == b f))
    total r (fun _ => total X (fun _ => 1)) = X.length*Y ∧
    total r (fun f => total X (fun z => hit (edge (a f) z))) = p*Y ∧
    2*total r (fun f => total X (fun z => hit (line z (a f)))) = (p-1)*Y ∧
    total r (fun f => total X (fun z =>
      hit (edge (a f) z)*hit (edge z (b f)))) = 2*(Y-Z)+p*W ∧
    total r (fun f => total X (fun z =>
      hit (edge (a f) z)*hit (line z (b f)))) = Y-Z ∧
    2*total r (fun f => total X (fun z =>
      hit (line z (a f))*hit (line z (b f)))) = (p-1)*Z := by sorry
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
theorem factor (f : V → A) (b : List V) (p : Part V) : score f (b::p) = block f b*score f p := by sorry
theorem singleton (f : V → A) (x : V) (p : Part V) : score f ([x]::p) = score f p := by sorry
theorem insertion (f : V → A) (x : V) (b : List V) (ne : b≠[]) : block f (x::b) = -(matchesAt f x b)*block f b := by sorry
theorem flatten (x : V) (p q : Part V) (h : q ∈ attach x p) : q.flatten.Perm (x::p.flatten) ∧ ((∀ b ∈ p, b≠[]) → ∀ b ∈ q, b≠[]) := by sorry
theorem canonical (s : List V) (p : Part V) (m : p ∈ partitions s) : p.flatten.Perm s ∧ ∀ b ∈ p, b≠[] := by sorry
noncomputable def remove (x : V) (p : Part V) :=
  p.flatMap fun b => if x ∈ b then (if b.tail=[] then [] else [b.tail]) else [b]
theorem remove_fresh (x : V) (p : Part V) (k : x ∉ p.flatten) : remove x p=p := by sorry
theorem parent (x : V) (p q : Part V) (k : x ∉ p.flatten) (d : ∀ b ∈ p, b≠[]) (m : q ∈ ([x]::p)::attach x p) : remove x q = p := by sorry
theorem child_nd (x : V) (p : Part V) (k : x ∉ p.flatten) (d : ∀ b ∈ p, b≠[]) : (([x]::p)::attach x p).Nodup := by sorry
theorem partitions_nd (s : List V) (d : s.Nodup) : (partitions s).Nodup := by sorry
theorem attached (f : V → A) (x : V) (p : Part V) (d : ∀ b ∈ p, b≠[]) : total (attach x p) (score f) = -(matchesAt f x p.flatten)*score f p := by sorry
theorem flat_total {X Y : Type} (l : List X) (g : X → List Y) (f : Y → Int) : total (l.flatMap g) f = total l (fun t => total (g t) f) := by sorry
theorem sum_congr (l r : List Int) (p : l.Perm r) : l.sum=r.sum := by sorry
theorem recurrence (f : V → A) (x : V) (s : List V) : total (partitions (x::s)) (score f) = (1-matchesAt f x s)*total (partitions s) (score f) := by sorry
theorem inversion (f : V → A) (s : List V) : total (partitions s) (score f) = hit (decide (s.map f).Nodup) := by sorry
theorem by_partition (s : List V) (maps : List (V → A)) : total maps (fun f => hit (decide (s.map f).Nodup)) = total (partitions s) (fun p => mu p * total maps (fun f => hit (decide (respects f p)))) := by sorry
def relation (p : Part V) (x y : V) := ∃ b ∈ p, x ∈ b ∧ y ∈ b
theorem quotient_maps (p : Part V) (f : V → A) : respects f p ↔ ∃ g : Quot (relation p) → A, (∀ x, g (Quot.mk (relation p) x) = f x) ∧ ∀ h : Quot (relation p) → A, (∀ x, h (Quot.mk (relation p) x) = f x) → h=g := by sorry
open Lean.Grind Farey Cuts
variable {R : Type} [Field R]
theorem common_parallel (v w z : Frame R) (h : edge v z) (g : edge z w) (d : line v w) : same v.x w.x := by sorry
theorem three_common (v w x y z : Frame R) (vx : edge v x) (vy : edge v y) (vz : edge v z) (xw : edge x w) (yw : edge y w) (zw : edge z w) (ne : ¬same v.x w.x) : same x.x y.x ∨ same x.x z.x ∨ same y.x z.x := by sorry
end Mobius
end
