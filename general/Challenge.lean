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
theorem det (w : List R) : (M w).a*(M w).d - (M w).b*(M w).c = 1 := by sorry
theorem assoc (P Q T : Mat R) : mul (mul P Q) T = mul P (mul Q T) := by sorry
theorem concat (l r : List R) : M (l ++ r) = mul (M r) (M l) := by sorry
theorem one (x : R) : M [x] = step x := by sorry
theorem recur (w : List R) (x y : R) : K (w ++ [x,y]) = y*K (w ++ [x]) - K w := by sorry
theorem cap (b : List R) : (∃ x y : R, solution (x :: (b ++ [y]))) ↔ sign (K b) := by sorry
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
omit [CommRing R] in
theorem turn_length (w : List R) (rev : Bool) (k : Nat) : (turn w rev k).length = w.length := by sorry
theorem split_iff (w : List R) : reducible w ↔ ∃ rev k r, cut w rev k r := by sorry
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
theorem cast_matrix (m : Nat) [NeZero m] (w : List Int) : M (red m w) = liftMat m (M w) := by sorry
theorem cast_iff (m : Nat) [NeZero m] (x y : Int) : (IntCast.intCast x : Fin m) = (IntCast.intCast y : Fin m) ↔ (m : Int) ∣ x-y := by sorry
theorem crt (odd : p % 2 = 1) (x y : Int) : (IntCast.intCast x : Fin (2*p)) = (IntCast.intCast y : Fin (2*p)) ↔ (IntCast.intCast x : Fin 2) = (IntCast.intCast y : Fin 2) ∧ (IntCast.intCast x : Fin p) = (IntCast.intCast y : Fin p) := by sorry
omit [NeZero p] in
theorem crt_surj (odd : p % 2 = 1) (u : Fin 2) (v : Fin p) : ∃ z : Nat, z < 2*p ∧ z % 2 = u.val ∧ z % p = v.val := by sorry
theorem crt_sign (odd : p % 2 = 1) (x : Int) : sign (IntCast.intCast x : Fin (2*p)) ↔ sign (IntCast.intCast x : Fin 2) ∧ sign (IntCast.intCast x : Fin p) := by sorry
theorem crt_solution (odd : p % 2 = 1) (w : List Int) : solution (red (2*p) w) ↔ solution (red 2 w) ∧ solution (red p w) := by sorry
theorem red_drop (m : Nat) [NeZero m] (w : List Int) (rev : Bool) (k r : Nat) : (turn (red m w) rev k).drop ((red m w).length-r) = red m ((turn w rev k).drop (w.length-r)) := by sorry
theorem crt_cut (odd : p % 2 = 1) (w : List Int) (rev : Bool) (k r : Nat) : cut (red (2*p) w) rev k r ↔ cut (red 2 w) rev k r ∧ cut (red p w) rev k r := by sorry
theorem simultaneous (odd : p % 2 = 1) (w : List Int) : reducible (red (2*p) w) ↔ ∃ rev k r, cut (red 2 w) rev k r ∧ cut (red p w) rev k r := by sorry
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
theorem recover (P : Mat R) (z : R × R) (h : oriented P) (hz : cross (top P) z = 1) : top (mul (step (cross (bot P) z)) P) = z ∧ ∀ x, top (mul (step x) P) = z → x = cross (bot P) z := by sorry
theorem path_entry (w : List R) (P : Mat R) (h : oriented P) : cross (bot P) (top (mul (M w) P)) = K w := by sorry
theorem path_twist (w : List R) (P : Mat R) (s : R) (h : oriented P) : mul (M w) P = mul (scalar s) P ↔ M w = scalar s := by sorry
theorem common (x y z : R × R) (t : R) (h : cross x y * t = 1) (a b : R) : cross x z = a ∧ cross y z = b ↔ z = ((a*y.1-b*x.1)*t,(a*y.2-b*x.2)*t) := by sorry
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
theorem following (P : Mat R) (w : List R) : ∃ zs, follows P w zs := by sorry
theorem next_ok (P : Mat R) (h : oriented P) (x : R) : oriented (nextFrame P x) := by sorry
theorem next_bot (P : Mat R) (x : R) : bot (nextFrame P x) = top P := by sorry
theorem run_ok (P : Mat R) (h : oriented P) (w : List R) : oriented (mul (M w) P) := by sorry
theorem signed_edge (v w z : R × R) (e : same v w) : sign (cross v z) ↔ sign (cross w z) := by sorry
theorem lift_one (P : Mat R) (h : oriented P) (z : R × R) (e : sign (cross (top P) z)) : ∃ x, same (top (nextFrame P x)) z := by sorry
theorem decode (P Q : Mat R) (h : oriented P) (a : agrees P Q) (zs : List (R × R)) (e : walks Q zs) : ∃ w, follows P w zs := by sorry
theorem unique_step (P : Mat R) (h : oriented P) (x y : R) (z : R × R) (hx : same (top (nextFrame P x)) z) (hy : same (top (nextFrame P y)) z) : x = y := by sorry
theorem unique_word (P : Mat R) (h : oriented P) (zs : List (R × R)) (u v : List R) (hu : follows P u zs) (hv : follows P v zs) : u=v := by sorry
theorem follow_data (P Q : Mat R) (h : oriented P) (a : agrees P Q) (w : List R) (zs : List (R × R)) (f : follows P w zs) : walks Q zs ∧ w.length = zs.length ∧ agrees (mul (M w) P) (lastFrame Q zs) := by sorry
theorem agree_transfer (P Q S : Mat R) (a : agrees P Q) : agrees P S ↔ agrees Q S := by sorry
theorem twist_iff (P T : Mat R) (h : oriented P) (k : oriented T) : agrees T P ↔ ∃ s, sign s ∧ T = mul (scalar s) P := by sorry
theorem closed_iff (P : Mat R) (h : oriented P) (w : List R) (zs : List (R × R)) (f : follows P w zs) : closed P zs ↔ solution w := by sorry
theorem closed_lift (P : Mat R) (h : oriented P) (zs : List (R × R)) (hc : closed P zs) : ∃ w, follows P w zs ∧ solution w ∧ w.length = zs.length ∧ ∀ v, follows P v zs → w = v := by sorry
def equiv : List (R × R) → List (R × R) → Prop
  | [], [] => True
  | z :: zs, v :: vs => same z v ∧ equiv zs vs
  | _, _ => False
theorem same_classes (P : Mat R) (w : List R) (zs vs : List (R × R)) (h : follows P w zs) : follows P w vs ↔ equiv zs vs := by sorry
theorem word_walk (P : Mat R) (h : oriented P) (w : List R) (hw : solution w) : ∃ zs, follows P w zs ∧ closed P zs ∧ w.length = zs.length ∧ ∀ vs, follows P w vs ↔ equiv zs vs := by sorry
theorem arc (P : Mat R) (h : oriented P) (a b r : List R) (u v t : List (R × R)) (f : follows P (a ++ b ++ r) (u ++ v ++ t)) (ha : a.length = u.length) (hb : b.length = v.length) : sign (cross (bot (lastFrame P u)) (top (lastFrame P (u ++ v)))) ↔ sign (K b) := by sorry
theorem binary_edges : ∀ x y : Fin 2 × Fin 2, sign (cross x y) ↔ x ≠ (0,0) ∧ y ≠ (0,0) ∧ x ≠ y := by sorry
theorem binary_reduces (w : List (Fin 2)) (h : 5 ≤ w.length) : reducible w := by sorry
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
theorem distribute (l : List α) (u v : Int) (f g : α → Int) : total l (fun a => u*f a - v*g a) = u*total l f - v*total l g := by sorry
theorem scale (l : List α) (u : Int) (f : α → Int) : total l (fun a => u*f a) = u*total l f := by sorry
theorem swap (l : List α) (m : List β) (f : α → β → Int) : total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by sorry
theorem incExc (d : List D) (f : D → Bool) : total (subsets d) (fun s => alt s * hit (s.all f)) = 1 - hit (d.any f) := by sorry
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
theorem per_pair (d : List D) (a b : D → Bool) : obstruct d a b = total (subsets d) (fun s => (alt s * (hit (s.all a)-1))*hit (s.all b)) := by sorry
theorem weighted (d : List D) (A B : List (D → Bool)) : total A (fun a => total B (fun b => obstruct d a b)) = total (subsets d) (fun s => (alt s * total A (fun a => hit (s.all a)-1)) * total B (fun b => hit (s.all b))) := by sorry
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
theorem affine (l : List X) (f g : X → Int) (a b c : Int) : total l (fun z => a*f z + b + c*g z) = a * total l f + b * (l.length : Int) + c * total l g := by sorry
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
variable [BEq X] (h : Laws N e d p)
include h
theorem three (x y : X) : walks N e y 2 x = p * hit (e x y) + 2*(p-1) + 2*hit (d x y) := by sorry
theorem four (x y : X) : walks N e y 3 x = p^2 * hit (x == y) + 2*(p^2+1) + (-2*(p+1))*hit (d x y) := by sorry
theorem five (x y : X) : walks N e y 4 x = p^2 * hit (e x y) + 2*(p^3-1) + 2*(p+1)*hit (d x y) := by sorry
omit h [BEq X] in
theorem bounds (l : List X) (f : X → Int) (a b c : Int) (hf : ∀ z, a ≤ c*f z ∧ c*f z ≤ b) : a*(l.length : Int) ≤ c*total l f ∧ c*total l f ≤ b*(l.length : Int) := by sorry
theorem uniform (hp : 3 ≤ p) (k : Nat) (x y : X) : 2*(p-2)*p^(k+4) ≤ (p^2-1)*walks N e y (k+4) x ∧ (p^2-1)*walks N e y (k+4) x ≤ 2*(p+2)*p^(k+4) := by sorry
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
theorem turn (v : Frame R) (t : R) : cross v.x (stepV v t).x = 1 := by sorry
theorem linear (v w : Frame R) (t : R) : cross (stepV v t).x w.x = cross v.u w.x + t*cross v.x w.x := by sorry
theorem identify (x y z : R × R) (h : cross x y = 1) (a : cross x z = 0) : sign (cross y z) ↔ same x z := by sorry
theorem both_zero (v w : Frame R) (a : cross v.x w.x = 0) : cross v.u w.x ≠ 0 := by sorry
theorem same_step (v w : Frame R) (t : R) : same (stepV v t).x w.x ↔ sign (cross v.x w.x) ∧ cross (stepV v t).x w.x = 0 := by sorry
theorem frame_complete (v w : Frame R) : sign (cross v.x w.x) ↔ ∃ t, same (stepV v t).x w.x := by sorry
theorem frame_unique (v : Frame R) (s t : R) : same (stepV v s).x (stepV v t).x → s=t := by sorry
omit [Field R] in
theorem entries (l : List R) (c : Int) : total l (fun _ => c) = l.length*c := by sorry
omit [Field R] in
theorem one (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (P : R → Prop) (y : R) (eq : ∀ t, P t ↔ t=y) : total l (fun t => hit (decide (P t))) = 1 := by sorry
theorem linear_count (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (a b c : R) (ne : a ≠ 0) : total l (fun t => hit (decide (b+t*a=c))) = 1 := by sorry
theorem split_sign (l : List R) (a b : R) (odd : (2:R) ≠ 0) : total l (fun t => hit (decide (sign (b+t*a)))) = total l (fun t => hit (decide (b+t*a=1))) + total l (fun t => hit (decide (b+t*a= -1))) := by sorry
theorem mapped (l : List R) (v : Frame R) (f : Frame R → Int) : total (nb l v) f = total l (fun t => f (stepV v t)) := by sorry
theorem lines (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (v w : Frame R) : total (nb l v) (fun z => hit (line z w)) = 1-hit (line v w) := by sorry
theorem common_count (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R) ≠ 0) (v w : Frame R) : Mixing.walks (nb l) edge w 1 v = l.length * hit (v == w) + 2*(1-hit (line v w)) := by sorry
theorem single (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (v w : Frame R) : total (nb l v) (fun z => hit (z == w)) = hit (edge v w) := by sorry
theorem laws (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R) ≠ 0) : Mixing.Laws (nb l) edge line (l.length : Int) := by sorry
theorem frame_exists (x : R × R) (h : x ≠ (0,0)) : ∃ v : Frame R, v.x = x := by sorry
theorem mixing (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) (hp : 3 ≤ (l.length : Int)) (k : Nat) (v w : Frame R) :
    let p : Int := l.length
    let a := Mixing.walks (nb l) edge w (k+4) v
    2*(p-2)*p^(k+4) ≤ (p^2-1)*a ∧ (p^2-1)*a ≤ 2*(p+2)*p^(k+4) := by sorry
theorem edge_totals (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) (v w : Frame R) (a : sign (cross v.x w.x)) :
    let p : Int := l.length
    let T := fun n : Nat => Mixing.walks (nb l) edge w (n-2) v
    T 3 = 2 ∧ T 4 = 3*p-2 ∧ T 5 = 2*p^2+2 ∧ T 6 = 2*p^3+p^2-2 ∧
    T 7 = 2*p^4+2*p^2+2 := by sorry
theorem forces (a x z b : Frame R) (left : sign (cross a.x x.x)) (right : sign (cross z.x b.x)) (eq : same x.x z.x) : edge a z = true ∧ edge x b = true := by sorry
end Farey
end
section
-- Avoidance
open Sieve
namespace Avoidance
variable {X I : Type}
theorem paired (S E Y : I → Bool) (prev next : I → I) (left : ∀ i, prev (next i) = i) (forces : ∀ i, Y i → E i ∧ E (prev i)) : (∃ i, S i ∧ E i) ↔ (∃ i, S i ∧ E i ∧ Y i = false ∧ Y (next i) = false) ∨ (∃ i, Y i ∧ (S i ∨ S (prev i))) := by sorry
theorem permSum (a b : List Int) (p : a.Perm b) : a.sum = b.sum := by sorry
theorem intensity (l : List I) (prev : I → I) (s : I → Bool) (cycle : (l.map prev).Perm l) : total l (fun i => hit (s i) + hit (s i || s (prev i))) = 2 * total l (fun i => hit (s i)) + total l (fun i => hit (s i && !s (prev i))) := by sorry
abbrev Event (X : Type) := X → Bool
def mass (w : List X) (f : Event X) := total w (fun x => hit (f x))
def noneOf (l : List (Event X)) : Event X := fun x => !(l.any (fun f => f x))
def both (F G : Event X) : Event X := fun x => F x && G x
theorem mass_bounds (w : List X) (f : Event X) : 0 ≤ mass w f ∧ mass w f ≤ w.length := by sorry
theorem step (w : List X) (F : Event X) (l : List (Event X)) : mass w (noneOf (F::l)) = mass w (noneOf l) - mass w (both F (noneOf l)) := by sorry
def gap (w : List X) (F H : Event X) :=
  (w.length : Int)*mass w (both F H) - mass w F * mass w H
def within (a e : Int) := -e ≤ a ∧ a ≤ e
theorem scaled {a e k : Int} (h : within a e) (hk : 0 ≤ k) : within (k*a) (k*e) := by sorry
theorem add {a b e f : Int} (h : within a e) (g : within b f) : within (a+b) (e+f) := by sorry
theorem omit_tests (w : List X) (F H H' M : Event X) (rel : ∀ x, H x = (H' x && !M x)) (err : Int) (far : within (gap w F H') err) : within (gap w F H) (err + (w.length : Int)*mass w (both F M) + mass w F * mass w M) := by sorry
def prod (w : List X) (l : List (Event X)) :=
  (l.map (fun f => (w.length : Int) - mass w f)).prod
def delta (w : List X) (l : List (Event X)) :=
  (w.length : Int)*((w.length : Int)*prod w l - (w.length : Int)^l.length*mass w (noneOf l))
def budget (cost : Event X → List (Event X) → Int) : List (Event X) → Int
  | [] => 0
  | f::t => cost f t + budget cost t
def valid (w : List X) (cost : Event X → List (Event X) → Int) : List (Event X) → Prop
  | [] => True
  | f::t => within (gap w f (noneOf t)) (cost f t) ∧ valid w cost t
theorem product_error (w : List X) (l : List (Event X)) (cost : Event X → List (Event X) → Int) (h : valid w cost l) : within (delta w l) ((w.length : Int)^l.length * budget cost l) := by sorry
theorem peak (u v : Int) (hu : 0 ≤ u) (hv : 0 < v) : 27*(u^2*v-u^3) ≤ 4*v^3 ∧ (27*(u^2*v-u^3) = 4*v^3 ↔ 3*u = 2*v) := by sorry
end Avoidance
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
theorem spec (m : Nat) [NeZero m] (w : List Int) (d : D) : profile m w d = true ↔ cut (red m w) d.1 d.2.1 d.2.2 := by sorry
theorem exhaustive (m : Nat) [NeZero m] (w : List Int) : (tests w.length).any (profile m w) = true ↔ reducible (red m w) := by sorry
theorem obstruction {p : Nat} [NeZero p] (odd : p % 2 = 1) (w : List Int) (len : 5 ≤ w.length) : obstruct (tests w.length) (profile 2 w) (profile p w) = 1 ↔ reducible (red 2 w) ∧ reducible (red p w) ∧ ¬reducible (red (2*p) w) := by sorry
theorem per_word {p : Nat} [NeZero p] (odd : p % 2 = 1) (w : List Int) (len : 5 ≤ w.length) : total (subsets (tests w.length)) (fun s => alt s*(hit (s.all (profile 2 w))-1)*hit (s.all (profile p w))) = 1 ↔ reducible (red 2 w) ∧ reducible (red p w) ∧ ¬reducible (red (2*p) w) := by sorry
end Profiles
end
section
-- Roots
open Lean.Grind
namespace Roots
variable {R : Type} [Field R] [DecidableEq R]
open scoped Classical
noncomputable def chi (d : R) : Int :=
  if d = 0 then 0 else if ∃ y : R, y*y = d then 1 else -1
theorem quadratic (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R) ≠ 0) (b c s d : R) (hs : s ≠ 0) (hd : b*b-4*c=s*s*d) : ((l.filter (fun x => decide (x*x+b*x+c=0))).length : Int) = 1+chi d := by sorry
theorem prism (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R) ≠ 0) : ((l.filter (fun x => decide (x*x-x+2=0))).length : Int) = 1+chi (-7:R) := by sorry
omit [DecidableEq R] in
theorem prism_test (x : R) (odd : (2:R) ≠ 0) : ((x*(1-x) = 2 ∨ x*(1-x) = -2) ∧ x ≠ 2 ∧ x ≠ -1) ↔ x*x-x+2=0 := by sorry
end Roots
end
section
-- Tally
namespace Tally
open Lean.Grind
open scoped Classical
variable {R : Type}
noncomputable def size (l : List R) (P : R → Prop) : Int :=
  (l.filter (fun x => decide (P x))).length
theorem same (l : List R) {P Q : R → Prop} (e : ∀ x, P x ↔ Q x) : size l P = size l Q := by sorry
theorem union (l : List R) (P Q : R → Prop) (d : ∀ x, P x → ¬Q x) : size l (fun x => P x ∨ Q x) = size l P + size l Q := by sorry
variable [Field R]
theorem linear (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (a b : R) (ha : a ≠ 0) : size l (fun x => a*x+b=0) = 1 := by sorry
theorem mono (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R) ≠ 0) (b c s d : R) (hs : s ≠ 0) (hd : b*b-4*c=s*s*d) : size l (fun x => x*x+b*x+c=0) = 1+Roots.chi d := by sorry
end Tally
end
section
-- Rows
namespace Rows
structure Cores where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int
  j : Int
  k : Int
  l : Int
def rows (p : Int) (z : Cores) : List (Int × Int) :=
  [(20*p-50+5*z.a, 30*p-140+25*z.a),
   (38*p^2-255*p+602+(12*p-95)*z.a+3*z.d-6*z.e,
    161*p^2-1740*p+4940+(126*p-961)*z.a+27*z.d-66*z.e),
   (56*p^3-658*p^2+3808*p-8526+(14*p^2-294*p+1603)*z.a
     -14*z.b+56*z.c-49*z.d+91*z.e-28*z.f-7*z.g+14*z.h-14*z.i+14*z.j+49*z.k+7*z.l,
    406*p^3-7924*p^2+57414*p-144536+(294*p^2-6020*p+31738)*z.a
     -238*z.b+1120*z.c-903*z.d+1967*z.e-532*z.f-147*z.g+294*z.h-252*z.i
     +294*z.j+1029*z.k+140*z.l)]
theorem collect (p a b c d e δ : Int) : rows p ⟨0,4+2*a+2*b,0,2+2*c,0,4+2*d+2*e,8,0,2+2*a,0,2*δ,0⟩ = [(20*p-50,30*p-140), (38*p^2-255*p+608+6*c,161*p^2-1740*p+4994+54*c), (56*p^3-658*p^2+3808*p-8876-56*a-28*b-98*c-56*(d+e)+98*δ, 406*p^3-7924*p^2+57414*p-151102-980*a-476*b-1806*c-1064*(d+e)+2058*δ)] := by sorry
theorem boundaries : rows 3 ⟨2,0,0,0,0,0,0,0,0,0,0,0⟩ = [(20,0),(61,3),(182,0)] ∧ rows 5 ⟨0,4,2,0,2,0,0,0,0,0,0,0⟩ = [(50,10),(265,133),(1302,406)] ∧ rows 7 ⟨0,4,0,2,0,4,8,0,0,0,2,0⟩ = [(90,70),(685,703),(4872,4340)] := by sorry
open Cuts
def pent : List Int := [6,3,5,3,6]
theorem example10 : solution (red 10 pent) ∧ reducible (red 2 pent) ∧ reducible (red 5 pent) ∧ ¬reducible (red 10 pent) := by sorry
end Rows
end
section
-- Exclusions
open Lean.Grind
namespace Exclusions
open scoped Classical
variable {R : Type} [Field R]
structure Good (R : Type) [Field R] : Prop where
  two : (2:R) ≠ 0
  three : (3:R) ≠ 0
  five : (5:R) ≠ 0
def check_B_0000 (x : R) : Prop := (-x^4 + 2*x^3 + 2*x + 1) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((3 - x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((3 - x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x^2 + 1) : R) ≠ 0) ∧ (((3 - x) : R) ≠ 0 ∨ ((-x^2 + 2*x + 1) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x^2) : R) ≠ 0) ∧ (((3*x - 1) : R) ≠ 0 ∨ ((x^2 + x) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-x^2 - x) : R) ≠ 0)
theorem B_0000 (x : R) (ok : Good R) : check_B_0000 x ↔ (x^2 - 2*x - 1) = 0 ∨ (x^2 + 1) = 0 := by sorry
theorem B_0000_distinct (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) : (x^2 + 1) ≠ 0 := by sorry
theorem count_B_0000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_B_0000 = (1+Roots.chi (2:R)) + (1+Roots.chi (-1:R)) := by sorry
def check_B_1000 (x : R) : Prop := (-x^4 - 2*x^3 - 2*x + 1) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((x + 3) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((x + 3) : R) ≠ 0 ∨ ((x^2 + 2*x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x^2 - 1) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x^2) : R) ≠ 0) ∧ (((3*x + 1) : R) ≠ 0 ∨ ((x^2 - x) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x^2 + x) : R) ≠ 0)
theorem B_1000 (x : R) (ok : Good R) : check_B_1000 x ↔ (x^2 + 1) = 0 ∨ (x^2 + 2*x - 1) = 0 := by sorry
theorem B_1000_distinct (x : R) (ok : Good R) (h : (x^2 + 1) = 0) : (x^2 + 2*x - 1) ≠ 0 := by sorry
theorem count_B_1000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_B_1000 = (1+Roots.chi (-1:R)) + (1+Roots.chi (2:R)) := by sorry
def check_D_0000 (x : R) : Prop := (-x^4 + 2*x^3 - x^2 + 4) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0)
theorem D_0000 (x : R) (ok : Good R) : check_D_0000 x ↔ (x^2 - x + 2) = 0 := by sorry
theorem count_D_0000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_D_0000 = (1+Roots.chi (-7:R)) := by sorry
def check_D_1001 (x : R) : Prop := (-x^4 - 2*x^3 - x^2 + 4) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0)
theorem D_1001 (x : R) (ok : Good R) : check_D_1001 x ↔ (x^2 + x + 2) = 0 := by sorry
theorem count_D_1001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_D_1001 = (1+Roots.chi (-7:R)) := by sorry
def check_F_00000 (x : R) : Prop := (x^6 - 8*x^5 + 21*x^4 - 24*x^3 + 11*x^2 - 1) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((1 - x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 6*x + 1) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x + 5) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0) ∧ (((-x^2 + 3*x) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((-x^2 + x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((-x^2 + 3*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + x + 2) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((-2*x^2 + 3*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - 2*x + 1) : R) ≠ 0) ∧ (((x^3 - 4*x^2 + x + 2) : R) ≠ 0 ∨ ((x^2 - 6*x + 5) : R) ≠ 0) ∧ (((x^3 - 3*x - 2) : R) ≠ 0 ∨ ((2*x - 6) : R) ≠ 0) ∧ (((x^3 - 2*x^2 - 3*x) : R) ≠ 0 ∨ ((2*x^2 - 6*x) : R) ≠ 0)
theorem F_00000 (x : R) (ok : Good R) : check_F_00000 x ↔ (x^2 - 4*x - 1) = 0 := by sorry
theorem count_F_00000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_F_00000 = (1+Roots.chi (5:R)) := by sorry
def check_F_00001 (x : R) : Prop := (x^6 - 4*x^5 + 9*x^4 - 16*x^3 + 19*x^2 - 12*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((1 - x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 6*x + 1) : R) ≠ 0) ∧ (((2*x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x + 5) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0) ∧ (((-x^2 + x - 2) : R) ≠ 0 ∨ ((-x - 1) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-x - 1) : R) ≠ 0) ∧ (((-x^2 - 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((-x^2 + x - 2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x^2 + x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((x^3 + x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x - 3) : R) ≠ 0) ∧ (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - 2*x + 1) : R) ≠ 0) ∧ (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((6*x - 2) : R) ≠ 0) ∧ (((x^3 + x + 2) : R) ≠ 0 ∨ ((2*x^2 - 2*x + 4) : R) ≠ 0)
theorem F_00001 (x : R) (ok : Good R) : check_F_00001 x ↔ (x^2 + 3) = 0 := by sorry
theorem count_F_00001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_F_00001 = (1+Roots.chi (-3:R)) := by sorry
def check_F_10110 (x : R) : Prop := (x^6 + 4*x^5 + 9*x^4 + 16*x^3 + 19*x^2 + 12*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-x^2 + 2*x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x + 5) : R) ≠ 0) ∧ (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 + 6*x + 1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0) ∧ (((x^2 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + x + 2) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((x^2 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((x^2 + x + 2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2*x^2 + x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 + 2*x + 1) : R) ≠ 0) ∧ (((x^3 + x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x - 3) : R) ≠ 0) ∧ (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((-6*x - 2) : R) ≠ 0) ∧ (((x^3 + x - 2) : R) ≠ 0 ∨ ((2*x^2 + 2*x + 4) : R) ≠ 0)
theorem F_10110 (x : R) (ok : Good R) : check_F_10110 x ↔ (x^2 + 3) = 0 := by sorry
theorem count_F_10110 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_F_10110 = (1+Roots.chi (-3:R)) := by sorry
def check_F_10111 (x : R) : Prop := (x^6 + 8*x^5 + 21*x^4 + 24*x^3 + 11*x^2 - 1) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-x^2 + 2*x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((2*x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x + 5) : R) ≠ 0) ∧ (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 + 6*x + 1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0) ∧ (((x^2 + x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((x^2 + 3*x) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧ (((x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((x^2 + x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((x^2 + 3*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x^2 + 3*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((x^3 + 4*x^2 + x - 2) : R) ≠ 0 ∨ ((x^2 + 6*x + 5) : R) ≠ 0) ∧ (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 + 2*x + 1) : R) ≠ 0) ∧ (((x^3 - 3*x + 2) : R) ≠ 0 ∨ ((-2*x - 6) : R) ≠ 0) ∧ (((x^3 + 2*x^2 - 3*x) : R) ≠ 0 ∨ ((2*x^2 + 6*x) : R) ≠ 0)
theorem F_10111 (x : R) (ok : Good R) : check_F_10111 x ↔ (x^2 + 4*x - 1) = 0 := by sorry
theorem count_F_10111 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_F_10111 = (1+Roots.chi (5:R)) := by sorry
def check_G_00001 (x : R) : Prop := (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((1 - 2*x) : R) ≠ 0) ∧ (((2 - 3*x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2 - 3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((1 - 4*x) : R) ≠ 0) ∧ (((3*x - 2) : R) ≠ 0 ∨ ((4*x - 3) : R) ≠ 0) ∧ (((1 - 2*x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x^2 - 2*x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2 - x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((2 - x) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-3*x) : R) ≠ 0 ∨ ((-4*x - 1) : R) ≠ 0) ∧ (((x - 2) : R) ≠ 0 ∨ ((4*x - 5) : R) ≠ 0) ∧ (((-2*x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((2*x^2 + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((2 - 4*x) : R) ≠ 0 ∨ ((4 - 8*x) : R) ≠ 0) ∧ (((-4*x^2 + 2*x) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0)
theorem G_00001 (x : R) (ok : Good R) : check_G_00001 x ↔ (2*x - 3) = 0 ∨ (2*x + 1) = 0 := by sorry
theorem G_00001_distinct (x : R) (ok : Good R) (h : (2*x - 3) = 0) : (2*x + 1) ≠ 0 := by sorry
theorem count_G_00001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_G_00001 = 1 + 1 := by sorry
def check_G_00010 (x : R) : Prop := (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((1 - 2*x) : R) ≠ 0) ∧ (((2 - x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((2 - x) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-3*x) : R) ≠ 0 ∨ ((-4*x - 1) : R) ≠ 0) ∧ (((x - 2) : R) ≠ 0 ∨ ((4*x - 5) : R) ≠ 0) ∧ (((-2*x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧ (((2*x^2 + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((2 - 3*x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2 - 3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((1 - 4*x) : R) ≠ 0) ∧ (((3*x - 2) : R) ≠ 0 ∨ ((4*x - 3) : R) ≠ 0) ∧ (((1 - 2*x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x^2 - 2*x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧ (((2 - 4*x) : R) ≠ 0 ∨ ((4 - 8*x) : R) ≠ 0) ∧ (((4*x^2 - 2*x) : R) ≠ 0 ∨ ((4*x - 2) : R) ≠ 0)
theorem G_00010 (x : R) (ok : Good R) : check_G_00010 x ↔ (2*x - 3) = 0 ∨ (2*x + 1) = 0 := by sorry
theorem G_00010_distinct (x : R) (ok : Good R) (h : (2*x - 3) = 0) : (2*x + 1) ≠ 0 := by sorry
theorem count_G_00010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_G_00010 = 1 + 1 := by sorry
def check_G_11001 (x : R) : Prop := (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2*x - 1) : R) ≠ 0) ∧ (((-3*x - 2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-3*x - 2) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((3*x + 2) : R) ≠ 0 ∨ ((-4*x - 3) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((4*x + 1) : R) ≠ 0) ∧ (((-2*x^2 - 2*x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((2*x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-x - 2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((-x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x + 2) : R) ≠ 0 ∨ ((-4*x - 5) : R) ≠ 0) ∧ (((-3*x) : R) ≠ 0 ∨ ((4*x - 1) : R) ≠ 0) ∧ (((-2*x^2 - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((4*x + 2) : R) ≠ 0 ∨ ((-8*x - 4) : R) ≠ 0) ∧ (((-4*x^2 - 2*x) : R) ≠ 0 ∨ ((-4*x - 2) : R) ≠ 0)
theorem G_11001 (x : R) (ok : Good R) : check_G_11001 x ↔ (2*x - 1) = 0 ∨ (2*x + 3) = 0 := by sorry
theorem G_11001_distinct (x : R) (ok : Good R) (h : (2*x - 1) = 0) : (2*x + 3) ≠ 0 := by sorry
theorem count_G_11001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_G_11001 = 1 + 1 := by sorry
def check_G_11010 (x : R) : Prop := (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2*x - 1) : R) ≠ 0) ∧ (((-x - 2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((-x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x + 2) : R) ≠ 0 ∨ ((-4*x - 5) : R) ≠ 0) ∧ (((-3*x) : R) ≠ 0 ∨ ((4*x - 1) : R) ≠ 0) ∧ (((-2*x^2 - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((2*x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((-3*x - 2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((-x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((-3*x - 2) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((3*x + 2) : R) ≠ 0 ∨ ((-4*x - 3) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((4*x + 1) : R) ≠ 0) ∧ (((-2*x^2 - 2*x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧ (((2*x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧ (((4*x + 2) : R) ≠ 0 ∨ ((-8*x - 4) : R) ≠ 0) ∧ (((4*x^2 + 2*x) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0)
theorem G_11010 (x : R) (ok : Good R) : check_G_11010 x ↔ (2*x - 1) = 0 ∨ (2*x + 3) = 0 := by sorry
theorem G_11010_distinct (x : R) (ok : Good R) (h : (2*x - 1) = 0) : (2*x + 3) ≠ 0 := by sorry
theorem count_G_11010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_G_11010 = 1 + 1 := by sorry
def check_I_00010 (x : R) : Prop := (4*x^5 - 8*x^4 + 8*x^3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧ (((2 - x) : R) ≠ 0) ∧ (((x^2 - x + 2) : R) ≠ 0 ∨ ((x - 2) : R) ≠ 0) ∧ (((x^2 + x - 2) : R) ≠ 0 ∨ ((x - 2) : R) ≠ 0) ∧ (((x^2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x^2) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧ (((-x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((4 - x^2) : R) ≠ 0) ∧ (((-x^3 + x^2 - 2*x) : R) ≠ 0 ∨ ((-x^2 + 4*x - 4) : R) ≠ 0) ∧ (((2*x^3 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((2*x^2 - 6*x + 4) : R) ≠ 0) ∧ (((3*x^2 - 2*x) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧ (((x^2 - x) : R) ≠ 0) ∧ (((-2*x^2 + 2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((-x^2 + x + 2) : R) ≠ 0) ∧ (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧ (((-x^3 + x) : R) ≠ 0 ∨ ((-x^2 + x + 2) : R) ≠ 0) ∧ (((2*x^3 - 2*x^2) : R) ≠ 0 ∨ ((2*x^2 - 4*x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2*x^2) : R) ≠ 0) ∧ (((-x^4 + x^3) : R) ≠ 0 ∨ ((-x^3 + 3*x^2) : R) ≠ 0) ∧ (((x^4 - 3*x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^3 - 3*x^2 + 4*x) : R) ≠ 0) ∧ (((x^4 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((x^3 - 3*x^2 + 4) : R) ≠ 0) ∧ (((-x^4 + 2*x^3 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((-x^3 + 3*x^2 - 4*x + 4) : R) ≠ 0)
theorem I_00010 (x : R) (ok : Good R) : check_I_00010 x ↔ (x^2 - 2*x + 2) = 0 := by sorry
theorem count_I_00010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_I_00010 = (1+Roots.chi (-1:R)) := by sorry
def check_I_00100 (x : R) : Prop := (-4*x^5 - 8*x^4 - 8*x^3) = 0 ∧ (((1) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((-x - 2) : R) ≠ 0) ∧ (((-x^2 - x - 2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 + x + 2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-2*x - 4) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x - 4) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 4) : R) ≠ 0) ∧ (((x^3 + x^2 + 2*x) : R) ≠ 0 ∨ ((x^2 + 4*x + 4) : R) ≠ 0) ∧ (((3*x^2 + 2*x) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧ (((-2*x^3 - 3*x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x^2 - 6*x - 4) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((x^2 + x - 2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0) ∧ (((x^3 - x) : R) ≠ 0 ∨ ((x^2 + x - 2) : R) ≠ 0) ∧ (((-x^3 - 2*x^2 - x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0) ∧ (((2*x^3 + 2*x^2) : R) ≠ 0 ∨ ((2*x^2 + 4*x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2*x^2) : R) ≠ 0) ∧ (((-x^4 - 3*x^3 - 2*x^2) : R) ≠ 0 ∨ ((-x^3 - 3*x^2 - 4*x) : R) ≠ 0) ∧ (((x^4 + x^3) : R) ≠ 0 ∨ ((x^3 + 3*x^2) : R) ≠ 0) ∧ (((-x^4 + 3*x^2 + 2*x) : R) ≠ 0 ∨ ((-x^3 - 3*x^2 + 4) : R) ≠ 0) ∧ (((x^4 + 2*x^3 + 3*x^2 + 2*x) : R) ≠ 0 ∨ ((x^3 + 3*x^2 + 4*x + 4) : R) ≠ 0)
theorem I_00100 (x : R) (ok : Good R) : check_I_00100 x ↔ (x^2 + 2*x + 2) = 0 := by sorry
theorem count_I_00100 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : Tally.size l check_I_00100 = (1+Roots.chi (-1:R)) := by sorry
def check_A_01 (R : Type) [Field R] : Prop := ((3) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0)
theorem count_A_01 (ok : Good R) : (if check_A_01 R then (1:Int) else 0) = 0 := by sorry
def check_A_10 (R : Type) [Field R] : Prop := ((3) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0)
theorem count_A_10 (ok : Good R) : (if check_A_10 R then (1:Int) else 0) = 0 := by sorry
def check_C_0010 (R : Type) [Field R] : Prop := ((5) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0)
theorem count_C_0010 (ok : Good R) : (if check_C_0010 R then (1:Int) else 0) = 0 := by sorry
def check_C_1100 (R : Type) [Field R] : Prop := ((5) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧ (((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-6) : R) ≠ 0)
theorem count_C_1100 (ok : Good R) : (if check_C_1100 R then (1:Int) else 0) = 0 := by sorry
def check_E_0000 (R : Type) [Field R] : Prop := ((15) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0)
theorem count_E_0000 (ok : Good R) : (if check_E_0000 R then (1:Int) else 0) = 0 := by sorry
def check_E_1011 (R : Type) [Field R] : Prop := ((15) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0)
theorem count_E_1011 (ok : Good R) : (if check_E_1011 R then (1:Int) else 0) = 0 := by sorry
def check_H_00101 (R : Type) [Field R] : Prop := ((-9) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((-3) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((12) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((8) : R) ≠ 0 ∨ ((12) : R) ≠ 0)
theorem count_H_00101 (ok : Good R) : (if check_H_00101 R then (1:Int) else 0) = 0 := by sorry
def check_H_11100 (R : Type) [Field R] : Prop := ((-9) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((-3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((8) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((-6) : R) ≠ 0)
theorem count_H_11100 (ok : Good R) : (if check_H_11100 R then (1:Int) else 0) = 0 := by sorry
def check_J_00000 (x : R) : Prop := ((-x^4 + 2*x^3 - x^2 + 4) : R) = 0 ∧ ((4*x^2 - 4*x + 4) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧ (((x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧ (((x^3 - 3*x^2) : R) ≠ 0 ∨ ((x^2 - 5*x + 2) : R) ≠ 0)
theorem count_J_00000 (l : List R) (ok : Good R) : Tally.size l check_J_00000 = 0 := by sorry
def check_J_00001 (x : R) : Prop := ((-x^4 + 2*x^3 - x^2 + 4) : R) = 0 ∧ ((-4*x^2 + 4*x + 4) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧ (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((x^3 + x^2) : R) ≠ 0 ∨ ((x^2 + 3*x - 2) : R) ≠ 0) ∧ (((x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - x - 2) : R) ≠ 0)
theorem count_J_00001 (l : List R) (ok : Good R) : Tally.size l check_J_00001 = 0 := by sorry
def check_J_10010 (x : R) : Prop := ((-x^4 - 2*x^3 - x^2 + 4) : R) = 0 ∧ ((-4*x^2 - 4*x + 4) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧ (((-x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((-x^2 - x + 2) : R) ≠ 0) ∧ (((-x^3 + x^2) : R) ≠ 0 ∨ ((-x^2 + 3*x + 2) : R) ≠ 0)
theorem count_J_10010 (l : List R) (ok : Good R) : Tally.size l check_J_10010 = 0 := by sorry
def check_J_10011 (x : R) : Prop := ((-x^4 - 2*x^3 - x^2 + 4) : R) = 0 ∧ ((4*x^2 + 4*x + 4) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧ (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧ (((x + 1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧ (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧ (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0) ∧ (((x) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((-x^2) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧ (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧ (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧ (((-x^3 - 3*x^2) : R) ≠ 0 ∨ ((-x^2 - 5*x - 2) : R) ≠ 0) ∧ (((-x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0)
theorem count_J_10011 (l : List R) (ok : Good R) : Tally.size l check_J_10011 = 0 := by sorry
def check_K_00100 (R : Type) [Field R] : Prop := ((7) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((-3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((-7) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((-7) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((8) : R) ≠ 0) ∧ (((-10) : R) ≠ 0 ∨ ((-18) : R) ≠ 0) ∧ (((-8) : R) ≠ 0 ∨ ((-12) : R) ≠ 0)
theorem count_K_00100 (ok : Good R) : (if check_K_00100 R then (1:Int) else 0) = (if (7:R)=0 then 1 else 0) := by sorry
def check_K_11001 (R : Type) [Field R] : Prop := ((7) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧ (((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((-9) : R) ≠ 0) ∧ (((-7) : R) ≠ 0 ∨ ((12) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((-7) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((8) : R) ≠ 0) ∧ (((-10) : R) ≠ 0 ∨ ((18) : R) ≠ 0) ∧ (((-8) : R) ≠ 0 ∨ ((12) : R) ≠ 0)
theorem count_K_11001 (ok : Good R) : (if check_K_11001 R then (1:Int) else 0) = (if (7:R)=0 then 1 else 0) := by sorry
def check_L_00001 (R : Type) [Field R] : Prop := ((24) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((5) : R) ≠ 0)
theorem count_L_00001 (ok : Good R) : (if check_L_00001 R then (1:Int) else 0) = 0 := by sorry
def check_L_10110 (R : Type) [Field R] : Prop := ((24) : R) = 0 ∧ (((1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧ (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧ (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧ (((4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧ (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧ (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧ (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧ (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧ (((-5) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧ (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0)
theorem count_L_10110 (ok : Good R) : (if check_L_10110 R then (1:Int) else 0) = 0 := by sorry
noncomputable def evaluated (l : List R) : Rows.Cores :=
  ⟨(if check_A_01 R then (1:Int) else 0) +
     (if check_A_10 R then (1:Int) else 0),
   Tally.size l check_B_0000 +
     Tally.size l check_B_1000,
   (if check_C_0010 R then (1:Int) else 0) +
     (if check_C_1100 R then (1:Int) else 0),
   Tally.size l check_D_0000 +
     Tally.size l check_D_1001,
   (if check_E_0000 R then (1:Int) else 0) +
     (if check_E_1011 R then (1:Int) else 0),
   Tally.size l check_F_00000 +
     Tally.size l check_F_00001 +
     Tally.size l check_F_10110 +
     Tally.size l check_F_10111,
   Tally.size l check_G_00001 +
     Tally.size l check_G_00010 +
     Tally.size l check_G_11001 +
     Tally.size l check_G_11010,
   (if check_H_00101 R then (1:Int) else 0) +
     (if check_H_11100 R then (1:Int) else 0),
   Tally.size l check_I_00010 +
     Tally.size l check_I_00100,
   Tally.size l check_J_00000 +
     Tally.size l check_J_00001 +
     Tally.size l check_J_10010 +
     Tally.size l check_J_10011,
   (if check_K_00100 R then (1:Int) else 0) +
     (if check_K_11001 R then (1:Int) else 0),
   (if check_L_00001 R then (1:Int) else 0) +
     (if check_L_10110 R then (1:Int) else 0)⟩
theorem evaluate (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) : evaluated l = ⟨0, 4+2*Roots.chi (-1:R)+2*Roots.chi (2:R), 0, 2+2*Roots.chi (-7:R), 0, 4+2*Roots.chi (5:R)+2*Roots.chi (-3:R), 8, 0, 2+2*Roots.chi (-1:R), 0, 2*(if (7:R)=0 then 1 else 0), 0⟩ := by sorry
end Exclusions
end
section
-- Frieze
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
theorem diagonal_bounds {n i j : Nat} (h : diagonal n i j) : 1 ≤ j - i - 1 ∧ j - i - 1 ≤ n - 3 := by sorry
theorem fromBranches {R : Type} [Field R] (l : List R)
    (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Exclusions.Good R) :
    let p : Int := l.length
    let δ : Int := if (7:R) = 0 then 1 else 0
    let a := Roots.chi (-1:R)
    let b := Roots.chi (2:R)
    let c := Roots.chi (-7:R)
    let d := Roots.chi (5:R)
    let e := Roots.chi (-3:R)
    Rows.rows p (Exclusions.evaluated l) =
      [(20*p-50,30*p-140),
       (38*p^2-255*p+608+6*c,161*p^2-1740*p+4994+54*c),
       (56*p^3-658*p^2+3808*p-8876-56*a-28*b-98*c-56*(d+e)+98*δ,
        406*p^3-7924*p^2+57414*p-151102-980*a-476*b-1806*c-1064*(d+e)+2058*δ)] := by sorry
end Frieze
end
