module
public import Std
@[expose] public section
section
-- Roots
open Lean.Grind
namespace Roots
variable {R : Type} [Field R] [DecidableEq R]
open scoped Classical
omit [DecidableEq R] in
private theorem sq_ne_zero (x : R) (h : x ≠ 0) : x*x ≠ 0 := by
  intro he
  have H : x=0 ∨ x=0 := by grind
  exact h (H.elim id id)
noncomputable def chi (d : R) : Int :=
  if d = 0 then 0 else if ∃ y : R, y*y = d then 1 else -1
theorem quadratic (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (b c s d : R) (hs : s ≠ 0) (hd : b*b-4*c=s*s*d) :
    ((l.filter (fun x => decide (x*x+b*x+c=0))).length : Int) = 1+chi d := by
  let f := fun x => decide (x*x+b*x+c=0)
  have noDup := nd.sublist (List.filter_sublist (p := f))
  have mem (x : R) : x ∈ l.filter f ↔ x*x+b*x+c=0 := by
    simp [f,full]
  have inv := Field.mul_inv_cancel odd
  have invS := Field.mul_inv_cancel hs
  have div4 (z : R) (h : 2*2*z=0) : z=0 := by
    have hh := sq_ne_zero 2 odd
    have hi := Field.mul_inv_cancel hh
    grind
  have criterion (x : R) : x*x+b*x+c=0 ↔ (2*x+b)*(2*x+b) = s*s*d := by
    rw [← hd]
    have fact : (2*x+b)*(2*x+b)-(b*b-4*c) = 2*2*(x*x+b*x+c) := by grind
    constructor
    · grind
    · intro hr
      apply div4
      rw [← fact,hr]; grind
  have both (x y : R) (hy : y*y=d) :
      x ∈ l.filter f ↔ x=(s*y-b)*((2:R)⁻¹) ∨ x=(-s*y-b)*((2:R)⁻¹) := by
    rw [mem, criterion, ← hy]
    have fact : (2*x+b)*(2*x+b)-s*s*(y*y) = (2*x+b-s*y)*(2*x+b+s*y) := by grind
    have lin (z : R) : 2*x+b=z ↔ x=(z-b)*((2:R)⁻¹) := by grind
    rw [← lin (s*y),← lin (-s*y)]
    grind
  change ((l.filter f).length : Int) = _
  unfold chi
  split
  next h =>
    have perm : (l.filter f).Perm [(-b)*((2:R)⁻¹)] := by
      apply (List.perm_ext_iff_of_nodup noDup (by simp)).mpr
      intro x
      rw [both x 0 (by grind)]
      simp only [List.mem_singleton]
      grind
    rw [perm.length_eq]; rfl
  next h =>
    split
    next he =>
      obtain ⟨y,hy⟩ := he
      have neq : (s*y-b)*((2:R)⁻¹) ≠ (-s*y-b)*((2:R)⁻¹) := by grind
      have perm : (l.filter f).Perm [(s*y-b)*((2:R)⁻¹),(-s*y-b)*((2:R)⁻¹)] := by
        apply (List.perm_ext_iff_of_nodup noDup (by simp [neq])).mpr
        intro x
        rw [both x y hy]
        simp
      rw [perm.length_eq]; rfl
    next he =>
      have empty : l.filter f = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx fx
        have h1 := (criterion x).mp ((mem x).mp (List.mem_filter.mpr ⟨hx,fx⟩))
        apply he
        refine ⟨(2*x+b)*s⁻¹,?_⟩
        grind
      rw [empty]; rfl
theorem prism (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) :
    ((l.filter (fun x => decide (x*x-x+2=0))).length : Int) = 1+chi (-7:R) := by
  have h := quadratic l nd full odd (-1) 2 1 (-7) (by grind) (by grind)
  have eq (x : R) : x*x-x+2 = x*x+(-1)*x+2 := by grind
  simp only [eq]
  exact h
omit [DecidableEq R] in
theorem prism_test (x : R) (odd : (2:R) ≠ 0) :
    ((x*(1-x) = 2 ∨ x*(1-x) = -2) ∧ x ≠ 2 ∧ x ≠ -1) ↔ x*x-x+2=0 := by
  have fact : (x-2)*(x+1) = -(x*(1-x)+2) := by grind
  have hh := sq_ne_zero 2 odd
  have h4 : (4:R) ≠ 0 := by
    rw [show (4:R) = 2*2 by grind]
    exact hh
  have fac : x*(1-x) = -2 → (x-2)*(x+1) = 0 := by grind
  grind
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
theorem reorder {l r : List R} (e : l.Perm r) : addUp l=addUp r := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [addUp,addUp,ih]
  | swap x y l => simp only [addUp]; grind
  | trans _ _ a b => exact a.trans b
theorem shifted (two : (2:R)=0) (l : List R) :
    addUp (l.map (fun x => x+1))=addUp l+(if l.length%2=1 then 1 else 0) := by
  induction l with
  | nil => simp only [List.map_nil,addUp,List.length_nil];grind
  | cons t l ih =>
    rw [List.map_cons,addUp,addUp,ih,List.length_cons]
    split <;> split <;> first | omega | grind
theorem nonzero (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : l.length%2=1) :
    (2:R)≠0 := by
  intro two
  have distinct : (l.map (fun x => x+1)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b _ _ h
    change a+1≠b+1
    grind
  have e : (l.map (fun x => x+1)).Perm l := by
    apply (List.perm_ext_iff_of_nodup distinct nd).mpr
    exact fun x => ⟨fun _ => full _,fun _ => List.mem_map.mpr ⟨x-1,full _,by grind⟩⟩
  have a := shifted two l
  rw [reorder e,ite_eq_left odd] at a
  have z : (0:R)≠1 := Field.zero_ne_one
  grind
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : l.length%2=1) (a b c : R) (nz : a≠0) :
    ((l.filter (fun x => decide (a*x*x+b*x+c=0))).length:Int) =
      1+Roots.chi (b*b-4*a*c) := by
  have two := nonzero l nd full odd
  have k := Field.mul_inv_cancel nz
  have m : a⁻¹≠0 := by
    intro e
    have t : (0:R)≠1 := Field.zero_ne_one
    grind
  have h (x : R) : a*x*x+b*x+c=0 ↔ x*x+(a⁻¹*b)*x+a⁻¹*c=0 := by
    constructor
    · intro e
      have := congrArg (fun y => a⁻¹*y) e
      grind
    · intro e
      have := congrArg (fun y => a*y) e
      grind
  simp only [h]
  exact Roots.quadratic l nd full two _ _ a⁻¹ _ m (by grind)
end OddOrder
end
