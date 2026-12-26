module
public import Std
@[expose] public section
section
-- Roots
open Lean.Grind
namespace Roots
variable {R : Type} [Field R] [DecidableEq R]
open scoped Classical
noncomputable def chi (d : R) : Int :=
  if d = 0 then 0 else if ∃ y : R, y*y = d then 1 else -1
end Roots
end
section
-- OddOrder
open Lean.Grind
open scoped Classical
namespace OddOrder
variable {R : Type} [Field R]
def addUp : List R → R
  | [] => 0
  | x::xs => x+addUp xs
theorem reorder {l r : List R} (e : l.Perm r) : addUp l=addUp r := by sorry
theorem shifted (two : (2:R)=0) (l : List R) : addUp (l.map (fun x => x+1))=addUp l+(if l.length%2=1 then 1 else 0) := by sorry
theorem nonzero (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : l.length%2=1) : (2:R)≠0 := by sorry
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : l.length%2=1) (a b c : R) (nz : a≠0) : ((l.filter (fun x => decide (a*x*x+b*x+c=0))).length:Int) = 1+Roots.chi (b*b-4*a*c) := by sorry
end OddOrder
end
