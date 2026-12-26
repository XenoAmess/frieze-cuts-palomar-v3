module
public import WordTables
@[expose] public section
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
theorem collect (p a b c d e δ : Int) :
    rows p ⟨0,4+2*a+2*b,0,2+2*c,0,4+2*d+2*e,8,0,2+2*a,0,2*δ,0⟩ =
    [(20*p-50,30*p-140),
     (38*p^2-255*p+608+6*c,161*p^2-1740*p+4994+54*c),
     (56*p^3-658*p^2+3808*p-8876-56*a-28*b-98*c-56*(d+e)+98*δ,
      406*p^3-7924*p^2+57414*p-151102-980*a-476*b-1806*c-1064*(d+e)+2058*δ)] := by
  simp only [rows,List.cons.injEq,Prod.mk.injEq]
  grind
theorem boundaries :
    rows 3 ⟨2,0,0,0,0,0,0,0,0,0,0,0⟩ = [(20,0),(61,3),(182,0)] ∧
    rows 5 ⟨0,4,2,0,2,0,0,0,0,0,0,0⟩ = [(50,10),(265,133),(1302,406)] ∧
    rows 7 ⟨0,4,0,2,0,4,8,0,0,0,2,0⟩ = [(90,70),(685,703),(4872,4340)] := by
  decide +kernel
open Cuts
def pent : List Int := [6,3,5,3,6]
theorem example10 : solution (red 10 pent) ∧ reducible (red 2 pent) ∧
    reducible (red 5 pent) ∧ ¬reducible (red 10 pent) := by
  have sm : M (red 10 pent) = scalar (-1) ∨ M (red 10 pent) = scalar 1 := by
    simp only [red, pent, List.map_cons, List.map_nil, M, mul, step, scalar, Mat.mk.injEq]
    decide +kernel
  refine ⟨?_,(split_iff _).mpr ⟨false,2,1,?_⟩,(split_iff _).mpr ⟨false,1,1,?_⟩,?_⟩
  · rcases sm with h|h
    · exact ⟨-1,Or.inr rfl,h⟩
    · exact ⟨1,Or.inl rfl,h⟩
  · unfold cut sign; decide +kernel
  · unfold cut sign; decide +kernel
  · rw [split_iff]
    rintro ⟨rev,k,r,hr,hl,hs⟩
    have hc : (red 10 pent).length = 5 := rfl
    have hk : turn (red 10 pent) rev k = turn (red 10 pent) false (min k 5) := by
      have symm : (red 10 pent).reverse = red 10 pent := rfl
      have he : turn (red 10 pent) rev k = turn (red 10 pent) false k := by
        cases rev <;> simp [turn,symm]
      rw [he]
      by_cases h : k ≤ 5
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega)]
        simp only [turn, Bool.false_eq_true, ite_false]
        rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega),
          List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega)]
    have check : ∀ i : Fin 6, ∀ j : Fin 2,
        ¬sign (K ((turn (red 10 pent) false i.val).drop (5-(j.val+1)))) := by
      unfold sign
      decide +kernel
    rw [hk,hc] at hs
    have hn := check ⟨min k 5,by omega⟩ ⟨r-1,by omega⟩
    simp only [show r-1+1 = r by omega] at hn
    exact hn hs
end Rows
end
section
-- Tally
namespace Tally
open Lean.Grind
open scoped Classical
variable {R : Type}
noncomputable def size (l : List R) (P : R → Prop) : Int :=
  (l.filter (fun x => decide (P x))).length
theorem same (l : List R) {P Q : R → Prop} (e : ∀ x, P x ↔ Q x) :
    size l P = size l Q := by
  have : P = Q := funext (fun x => propext (e x))
  rw [this]
theorem union (l : List R) (P Q : R → Prop) (d : ∀ x, P x → ¬Q x) :
    size l (fun x => P x ∨ Q x) = size l P + size l Q := by
  unfold size
  induction l with
  | nil => simp
  | cons a t ih =>
    simp at ih
    by_cases hp : P a
    · have hq := d a hp
      simp [hp,hq]; omega
    · by_cases hq : Q a <;> simp [hp,hq] <;> omega
variable [Field R]
theorem linear (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (a b : R) (ha : a ≠ 0) :
    size l (fun x => a*x+b=0) = 1 := by
  let f := fun x => decide (a*x+b=0)
  have h := Field.mul_inv_cancel ha
  have eq : (l.filter f).Perm [-b*a⁻¹] := by
    apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) (by simp)).mpr
    intro x
    simp only [List.mem_filter,full,f,decide_eq_true_eq,List.mem_singleton]
    grind
  unfold size
  exact congrArg (fun n : Nat => (n : Int)) eq.length_eq
theorem mono (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (b c s d : R) (hs : s ≠ 0) (hd : b*b-4*c=s*s*d) :
    size l (fun x => x*x+b*x+c=0) = 1+Roots.chi d := by
  have ht := Roots.quadratic l nd full odd b c s d hs hd
  unfold size
  rw [← ht]
end Tally
end
section
-- Exclusions
open Lean.Grind
namespace Exclusions
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {R : Type} [Field R]
private theorem opp {a : R} (h : a ≠ 0) : -a ≠ 0 := by grind
private theorem times {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have hh : a = 0 ∨ b = 0 := by grind
  exact hh.elim ha hb
private theorem bez {f : R} (g u v d : R) (root : f = 0) (hd : d ≠ 0)
    (h : u*f + v*g = d) : g ≠ 0 := by
  intro eq
  apply hd
  rw [← h, root, eq]
  grind
private theorem zero {a b : R} (h : a*b = 0) : a = 0 ∨ b = 0 := by grind
structure Good (R : Type) [Field R] : Prop where
  two : (2:R) ≠ 0
  three : (3:R) ≠ 0
  five : (5:R) ≠ 0
private theorem nzPair0 (x : R) (h : (x^2 - 2*x - 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair1 (x : R) (h : (x^2 - 2*x - 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (x - 2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair2 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair3 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (-1) (x - 1) 2 h ok.two (by grind)
private theorem nzPair4 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (3 - x) 2 h ok.two (by grind)
private theorem nzPair5 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (-2) (x - 2) 2 h ok.two (by grind)
private theorem nzPair6 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((3 - x) : R) ≠ 0 := bez (3 - x) (1) (x + 1) 2 h ok.two (by grind)
private theorem nzPair7 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (-1) (1 - x) 2 h ok.two (by grind)
private theorem nzPair8 (x : R) (h : (x^2 - 2*x - 1) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (-1) (2 - x) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair9 (x : R) (h : (x^2 - 2*x - 1) = 0) :
    ((x^2) : R) ≠ 0 := bez (x^2) (2*x - 1) (5 - 2*x) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair10 (x : R) (h : (x^2 - 2*x - 1) = 0) :
    ((-x^2) : R) ≠ 0 := bez (-x^2) (2*x - 1) (2*x - 5) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair11 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((x^2 + x) : R) ≠ 0 := bez (x^2 + x) (-3*x - 2) (3*x - 7) 2 h ok.two (by grind)
private theorem nzPair12 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((-x^2 - x) : R) ≠ 0 := bez (-x^2 - x) (-3*x - 2) (7 - 3*x) 2 h ok.two (by grind)
private theorem nzPair13 (x : R) (h : (x^2 + 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair14 (x : R) (h : (x^2 + 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-x) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair15 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair16 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x - 1) 2 h ok.two (by grind)
private theorem nzPair17 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (1 - x) 2 h ok.two (by grind)
private theorem nz4 (ok : Good R) : (4:R) ≠ 0 := by
  rw [show (4:R) = 2*2 by grind]
  exact times ok.two ok.two
private theorem nzPair18 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((-x^2 + 2*x + 1) : R) ≠ 0 := bez (-x^2 + 2*x + 1) (3 - x) (1 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair19 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (x + 1) 2 h ok.two (by grind)
private theorem nzPair20 (x : R) (h : (x^2 + 1) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (x) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair21 (x : R) (h : (x^2 + 1) = 0) :
    ((x^2) : R) ≠ 0 := bez (x^2) (1) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair22 (x : R) (h : (x^2 + 1) = 0) :
    ((-x^2) : R) ≠ 0 := bez (-x^2) (1) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair23 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((x^2 + x) : R) ≠ 0 := bez (x^2 + x) (x + 2) (-x - 1) 2 h ok.two (by grind)
private theorem nzPair24 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (1) (x - 1) 2 h ok.two (by grind)
private theorem nzPair25 (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    ((x^2 + 1) : R) ≠ 0 := bez (x^2 + 1) (x - 1) (3 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair26 (x : R) (h : (x^2 + 1) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair27 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair28 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((x^2 + 2*x - 1) : R) ≠ 0 := bez (x^2 + 2*x - 1) (x + 3) (-x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair29 (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    ((x^2 - x) : R) ≠ 0 := bez (x^2 - x) (2 - x) (x - 1) 2 h ok.two (by grind)
private theorem nzPair30 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair31 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair32 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (x + 2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair33 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair34 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (-1) (x + 1) 2 h ok.two (by grind)
private theorem nzPair35 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x - 3) 2 h ok.two (by grind)
private theorem nzPair36 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (-2) (x + 2) 2 h ok.two (by grind)
private theorem nzPair37 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair38 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((x + 3) : R) ≠ 0 := bez (x + 3) (1) (1 - x) 2 h ok.two (by grind)
private theorem nzPair39 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (x + 3) 2 h ok.two (by grind)
private theorem nzPair40 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (-1) (-x - 2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair41 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((x^2) : R) ≠ 0 := bez (x^2) (-2*x - 1) (2*x + 5) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair42 (x : R) (h : (x^2 + 2*x - 1) = 0) :
    ((-x^2) : R) ≠ 0 := bez (-x^2) (-2*x - 1) (-2*x - 5) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair43 (x : R) (ok : Good R) (h : (x^2 + 2*x - 1) = 0) :
    ((x^2 - x) : R) ≠ 0 := bez (x^2 - x) (3*x - 2) (-3*x - 7) 2 h ok.two (by grind)
private theorem nzPair44 (x : R) (h : (x^2 - x + 2) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair45 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair46 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (1 - x) 2 h ok.two (by grind)
private theorem nzPair47 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x) 2 h ok.two (by grind)
private theorem nzPair48 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (x - 1) 2 h ok.two (by grind)
private theorem nzPair49 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((2 - x) : R) ≠ 0 := bez (2 - x) (1) (x + 1) 4 h (nz4 ok) (by grind)
private theorem nzPair50 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (2) (1 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair51 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((-x^2 + x) : R) ≠ 0 := bez (-x^2 + x) (1) (1) 2 h ok.two (by grind)
private theorem nzPair52 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((x^2 + x) : R) ≠ 0 := bez (x^2 + x) (x + 2) (-x) 4 h (nz4 ok) (by grind)
private theorem nzPair53 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (x) 2 h ok.two (by grind)
private theorem nzPair54 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (2 - x) 4 h (nz4 ok) (by grind)
private theorem nz8 (ok : Good R) : (8:R) ≠ 0 := by
  rw [show (8:R) = 2*4 by grind]
  exact times ok.two (nz4 ok)
private theorem nzPair55 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((3 - x) : R) ≠ 0 := bez (3 - x) (1) (x + 2) 8 h (nz8 ok) (by grind)
private theorem nzPair56 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((x^2 + 1) : R) ≠ 0 := bez (x^2 + 1) (x + 1) (-x) 2 h ok.two (by grind)
private theorem nzPair57 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((-2*x^2) : R) ≠ 0 := bez (-2*x^2) (2*x + 4) (x + 1) 8 h (nz8 ok) (by grind)
private theorem nzPair58 (x : R) (ok : Good R) (h : (x^2 - x + 2) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair59 (x : R) (h : (x^2 + x + 2) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair60 (x : R) (h : (x^2 + x + 2) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair61 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair62 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-x - 1) 2 h ok.two (by grind)
private theorem nzPair63 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (-x) 2 h ok.two (by grind)
private theorem nzPair64 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (x + 1) 2 h ok.two (by grind)
private theorem nzPair65 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x + 2) : R) ≠ 0 := bez (x + 2) (1) (1 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair66 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (2) (-x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair67 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((-x^2 + x) : R) ≠ 0 := bez (-x^2 + x) (2 - x) (-x) 4 h (nz4 ok) (by grind)
private theorem nzPair68 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x^2 + x) : R) ≠ 0 := bez (x^2 + x) (1) (-1) 2 h ok.two (by grind)
private theorem nzPair69 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair70 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x - 2) 4 h (nz4 ok) (by grind)
private theorem nzPair71 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (x + 2) 4 h (nz4 ok) (by grind)
private theorem nzPair72 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((x^2 + 1) : R) ≠ 0 := bez (x^2 + 1) (1 - x) (x) 2 h ok.two (by grind)
private theorem nzPair73 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((-x - 3) : R) ≠ 0 := bez (-x - 3) (1) (x - 2) 8 h (nz8 ok) (by grind)
private theorem nzPair74 (x : R) (ok : Good R) (h : (x^2 + x + 2) = 0) :
    ((2*x^2) : R) ≠ 0 := bez (2*x^2) (4 - 2*x) (x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair75 (x : R) (h : (x^2 - 4*x - 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair76 (x : R) (h : (x^2 - 4*x - 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (x - 4) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair77 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair78 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (-1) (x - 3) 4 h (nz4 ok) (by grind)
private theorem nzPair79 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (-1) (3 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair80 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (-2) (x - 4) 2 h ok.two (by grind)
private theorem nzPair81 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((3 - x) : R) ≠ 0 := bez (3 - x) (-1) (1 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair82 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (5 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair83 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((-x^2 + 2*x + 1) : R) ≠ 0 := bez (-x^2 + 2*x + 1) (2 - x) (4 - x) 2 h ok.two (by grind)
private theorem nzPair84 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (1) (x - 5) 4 h (nz4 ok) (by grind)
private theorem nzPair85 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((4) : R) ≠ 0 := bez (4) (0) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair86 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (-2) (3 - x) 8 h (nz8 ok) (by grind)
private theorem nzPair87 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((1 - x^2) : R) ≠ 0 := bez (1 - x^2) (-x) (4 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair88 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((-2*x^2 - 2*x) : R) ≠ 0 := bez (-2*x^2 - 2*x) (-10*x - 8) (21 - 5*x) 8 h (nz8 ok) (by grind)
private theorem nzPair89 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (2) (5 - x) 8 h (nz8 ok) (by grind)
private theorem nz10 (ok : Good R) : (10:R) ≠ 0 := by
  rw [show (10:R) = 2*5 by grind]
  exact times ok.two ok.five
private theorem nzPair90 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((4 - 2*x) : R) ≠ 0 := bez (4 - 2*x) (-2) (2 - x) 10 h (nz10 ok) (by grind)
private theorem nzPair91 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((-2*x^2 + 3*x + 1) : R) ≠ 0 := bez (-2*x^2 + 3*x + 1) (17 - 10*x) (21 - 5*x) 4 h (nz4 ok) (by grind)
private theorem nzPair92 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((x^3 - 2*x^2 + x) : R) ≠ 0 := bez (x^3 - 2*x^2 + x) (-5*x^2 + 11*x - 8) (5*x - 21) 8 h (nz8 ok) (by grind)
private theorem nzPair93 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((x^2 - 6*x + 5) : R) ≠ 0 := bez (x^2 - 6*x + 5) (x - 3) (1 - x) 8 h (nz8 ok) (by grind)
private theorem nzPair94 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2*x - 6) : R) ≠ 0 := bez (2*x - 6) (-2) (x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair95 (x : R) (ok : Good R) (h : (x^2 - 4*x - 1) = 0) :
    ((2*x^2 - 6*x) : R) ≠ 0 := bez (2*x^2 - 6*x) (2*x - 8) (5 - x) 8 h (nz8 ok) (by grind)
private theorem nzPair96 (x : R) (h : (x^2 + 3) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair97 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair98 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-x) 3 h ok.three (by grind)
private theorem nzPair99 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair100 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (x + 1) 4 h (nz4 ok) (by grind)
private theorem nzPair101 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (1 - x) 4 h (nz4 ok) (by grind)
private theorem nz6 (ok : Good R) : (6:R) ≠ 0 := by
  rw [show (6:R) = 2*3 by grind]
  exact times ok.two ok.three
private theorem nz12 (ok : Good R) : (12:R) ≠ 0 := by
  rw [show (12:R) = 2*6 by grind]
  exact times ok.two (nz6 ok)
private theorem nzPair102 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((3 - x) : R) ≠ 0 := bez (3 - x) (1) (x + 3) 12 h (nz12 ok) (by grind)
private theorem nzPair103 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^2 + 1) : R) ≠ 0 := bez (x^2 + 1) (1) (-1) 2 h ok.two (by grind)
private theorem nzPair104 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (1) (x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair105 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (2) (1 - x) 8 h (nz8 ok) (by grind)
private theorem nzPair106 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((4) : R) ≠ 0 := bez (4) (0) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair107 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (2) (x + 1) 8 h (nz8 ok) (by grind)
private theorem nzPair108 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((1 - x^2) : R) ≠ 0 := bez (1 - x^2) (1) (1) 4 h (nz4 ok) (by grind)
private theorem nz24 (ok : Good R) : (24:R) ≠ 0 := by
  rw [show (24:R) = 2*12 by grind]
  exact times ok.two (nz12 ok)
private theorem nzPair109 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-2*x^2 - 2*x) : R) ≠ 0 := bez (-2*x^2 - 2*x) (2*x + 8) (x + 3) 24 h (nz24 ok) (by grind)
private theorem nzPair110 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^2 - 2*x + 5) : R) ≠ 0 := bez (x^2 - 2*x + 5) (1 - x) (x + 1) 8 h (nz8 ok) (by grind)
private theorem nzPair111 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair112 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-x^2 - 1) : R) ≠ 0 := bez (-x^2 - 1) (1) (1) 2 h ok.two (by grind)
private theorem nzPair113 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-2*x) : R) ≠ 0 := bez (-2*x) (2) (x) 6 h (nz6 ok) (by grind)
private theorem nzPair114 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^3 + x - 2) : R) ≠ 0 := bez (x^3 + x - 2) (-x^2 + x + 2) (x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair115 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^2 - 2*x + 1) : R) ≠ 0 := bez (x^2 - 2*x + 1) (3 - x) (x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair116 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^3 + 2*x^2 + x) : R) ≠ 0 := bez (x^3 + 2*x^2 + x) (-x^2 + x + 8) (x - 3) 24 h (nz24 ok) (by grind)
private theorem nzPair117 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^3 + x + 2) : R) ≠ 0 := bez (x^3 + x + 2) (-x^2 - x + 2) (x + 1) 8 h (nz8 ok) (by grind)
private theorem nzPair118 (x : R) (h : (x^2 + 3) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair119 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((-x - 3) : R) ≠ 0 := bez (-x - 3) (1) (x - 3) 12 h (nz12 ok) (by grind)
private theorem nzPair120 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2*x - 2) : R) ≠ 0 := bez (2*x - 2) (2) (-x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair121 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x + 3) : R) ≠ 0 := bez (x + 3) (1) (3 - x) 12 h (nz12 ok) (by grind)
private theorem nzPair122 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^2 - 1) : R) ≠ 0 := bez (x^2 - 1) (1) (-1) 4 h (nz4 ok) (by grind)
private theorem nzPair123 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2*x^2 - 2*x) : R) ≠ 0 := bez (2*x^2 - 2*x) (8 - 2*x) (x - 3) 24 h (nz24 ok) (by grind)
private theorem nzPair124 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (2) (-x) 6 h (nz6 ok) (by grind)
private theorem nzPair125 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^2 + 2*x + 1) : R) ≠ 0 := bez (x^2 + 2*x + 1) (x + 3) (-x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair126 (x : R) (ok : Good R) (h : (x^2 + 3) = 0) :
    ((x^3 - 2*x^2 + x) : R) ≠ 0 := bez (x^3 - 2*x^2 + x) (-x^2 - x + 8) (x + 3) 24 h (nz24 ok) (by grind)
private theorem nzPair127 (x : R) (h : (x^2 + 4*x - 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair128 (x : R) (h : (x^2 + 4*x - 1) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair129 (x : R) (h : (x^2 + 4*x - 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (x + 4) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair130 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (-1) (x + 3) 4 h (nz4 ok) (by grind)
private theorem nzPair131 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair132 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair133 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-2*x) : R) ≠ 0 := bez (-2*x) (-2) (-x - 4) 2 h ok.two (by grind)
private theorem nzPair134 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-x - 5) 4 h (nz4 ok) (by grind)
private theorem nzPair135 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-x - 3) : R) ≠ 0 := bez (-x - 3) (-1) (-x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair136 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-x^2 - 2*x + 1) : R) ≠ 0 := bez (-x^2 - 2*x + 1) (x + 2) (x + 4) 2 h ok.two (by grind)
private theorem nzPair137 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x + 3) : R) ≠ 0 := bez (x + 3) (-1) (x + 1) 4 h (nz4 ok) (by grind)
private theorem nzPair138 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((4) : R) ≠ 0 := bez (4) (0) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair139 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (-2) (x + 3) 8 h (nz8 ok) (by grind)
private theorem nzPair140 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x^2 - 1) : R) ≠ 0 := bez (x^2 - 1) (x) (-x - 4) 4 h (nz4 ok) (by grind)
private theorem nzPair141 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2*x - 2) : R) ≠ 0 := bez (2*x - 2) (2) (-x - 5) 8 h (nz8 ok) (by grind)
private theorem nzPair142 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x^2 + 6*x + 1) : R) ≠ 0 := bez (x^2 + 6*x + 1) (-x - 5) (x + 3) 8 h (nz8 ok) (by grind)
private theorem nzPair143 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (-1) (-x - 3) 4 h (nz4 ok) (by grind)
private theorem nzPair144 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x^2 + 2*x - 1) : R) ≠ 0 := bez (x^2 + 2*x - 1) (x + 2) (-x - 4) 2 h ok.two (by grind)
private theorem nzPair145 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2*x + 4) : R) ≠ 0 := bez (2*x + 4) (-2) (x + 2) 10 h (nz10 ok) (by grind)
private theorem nzPair146 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2*x^2 + 3*x - 1) : R) ≠ 0 := bez (2*x^2 + 3*x - 1) (10*x + 17) (-5*x - 21) 4 h (nz4 ok) (by grind)
private theorem nzPair147 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x^2 + 6*x + 5) : R) ≠ 0 := bez (x^2 + 6*x + 5) (-x - 3) (x + 1) 8 h (nz8 ok) (by grind)
private theorem nzPair148 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((x^3 + 2*x^2 + x) : R) ≠ 0 := bez (x^3 + 2*x^2 + x) (-5*x^2 - 11*x - 8) (5*x + 21) 8 h (nz8 ok) (by grind)
private theorem nzPair149 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((-2*x - 6) : R) ≠ 0 := bez (-2*x - 6) (-2) (-x - 1) 8 h (nz8 ok) (by grind)
private theorem nzPair150 (x : R) (ok : Good R) (h : (x^2 + 4*x - 1) = 0) :
    ((2*x^2 + 6*x) : R) ≠ 0 := bez (2*x^2 + 6*x) (-2*x - 8) (x + 5) 8 h (nz8 ok) (by grind)
private theorem nzPair151 (x : R) (h : (2*x - 3) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair152 (x : R) (h : (2*x - 3) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair153 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair154 (x : R) (h : (2*x - 3) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (-1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair155 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (2) 3 h ok.three (by grind)
private theorem nzPair156 (x : R) (h : (2*x - 3) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (-1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair157 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((-3) : R) ≠ 0 := bez (-3) (0) (-1) 3 h ok.three (by grind)
private theorem nzPair158 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((1 - 2*x) : R) ≠ 0 := bez (1 - 2*x) (-1) (-1) 2 h ok.two (by grind)
private theorem nzPair159 (x : R) (h : (2*x - 3) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (-1) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair160 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (-1) (1) 3 h ok.three (by grind)
private theorem nzPair161 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (-1) (-2) 3 h ok.three (by grind)
private theorem nzPair162 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((4*x - 3) : R) ≠ 0 := bez (4*x - 3) (-2) (1) 3 h ok.three (by grind)
private theorem nzPair163 (x : R) (h : (2*x - 3) = 0) :
    ((2 - x) : R) ≠ 0 := bez (2 - x) (1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair164 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((3) : R) ≠ 0 := bez (3) (0) (1) 3 h ok.three (by grind)
private theorem nzPair165 (x : R) (h : (2*x - 3) = 0) :
    ((4 - 2*x) : R) ≠ 0 := bez (4 - 2*x) (1) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair166 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (-1) (1) 5 h ok.five (by grind)
private theorem nz9 (ok : Good R) : (9:R) ≠ 0 := by
  rw [show (9:R) = 3*3 by grind]
  exact times ok.three ok.three
private theorem nzPair167 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((-3*x) : R) ≠ 0 := bez (-3*x) (-3) (-2) 9 h (nz9 ok) (by grind)
private theorem nzPair168 (x : R) (h : (2*x - 3) = 0) :
    ((4*x - 5) : R) ≠ 0 := bez (4*x - 5) (-2) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair169 (x : R) (h : (2*x - 3) = 0) :
    ((-2*x^2 + 2*x + 1) : R) ≠ 0 := bez (-2*x^2 + 2*x + 1) (-2*x - 1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair170 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((2 - 4*x) : R) ≠ 0 := bez (2 - 4*x) (-2) (-1) 4 h (nz4 ok) (by grind)
private theorem nzPair171 (x : R) (h : (2*x + 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair172 (x : R) (h : (2*x + 1) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair173 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair174 (x : R) (h : (2*x + 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (-1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair175 (x : R) (h : (2*x + 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair176 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-2) 3 h ok.three (by grind)
private theorem nzPair177 (x : R) (h : (2*x + 1) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (-1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair178 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((1 - 2*x) : R) ≠ 0 := bez (1 - 2*x) (1) (1) 2 h ok.two (by grind)
private theorem nzPair179 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (1) (1) 3 h ok.three (by grind)
private theorem nzPair180 (x : R) (h : (2*x + 1) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (1) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair181 (x : R) (h : (2*x + 1) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair182 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((4*x - 3) : R) ≠ 0 := bez (4*x - 3) (2) (-1) 5 h ok.five (by grind)
private theorem nzPair183 (x : R) (h : (2*x + 1) = 0) :
    ((1 - 2*x^2) : R) ≠ 0 := bez (1 - 2*x^2) (2*x - 1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair184 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((3) : R) ≠ 0 := bez (3) (0) (1) 3 h ok.three (by grind)
private theorem nzPair185 (x : R) (h : (2*x + 1) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (-1) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair186 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((4 - 2*x) : R) ≠ 0 := bez (4 - 2*x) (1) (1) 5 h ok.five (by grind)
private theorem nzPair187 (x : R) (h : (2*x + 1) = 0) :
    ((-4*x - 1) : R) ≠ 0 := bez (-4*x - 1) (2) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair188 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((x - 2) : R) ≠ 0 := bez (x - 2) (1) (-2) 5 h ok.five (by grind)
private theorem nzPair189 (x : R) (h : (2*x + 1) = 0) :
    ((-2*x^2 + 2*x + 1) : R) ≠ 0 := bez (-2*x^2 + 2*x + 1) (3 - 2*x) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair190 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((2 - 4*x) : R) ≠ 0 := bez (2 - 4*x) (2) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair191 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((-4*x^2 + 2*x) : R) ≠ 0 := bez (-4*x^2 + 2*x) (2 - 2*x) (-1) 2 h ok.two (by grind)
private theorem nzPair192 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((2*x + 1) : R) ≠ 0 := bez (2*x + 1) (-1) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair193 (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    ((4*x - 2) : R) ≠ 0 := bez (4*x - 2) (-2) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair194 (x : R) (ok : Good R) (h : (2*x + 1) = 0) :
    ((4*x^2 - 2*x) : R) ≠ 0 := bez (4*x^2 - 2*x) (2 - 2*x) (1) 2 h ok.two (by grind)
private theorem nzPair195 (x : R) (h : (2*x - 1) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair196 (x : R) (h : (2*x - 1) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair197 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair198 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair199 (x : R) (h : (2*x - 1) = 0) :
    ((x) : R) ≠ 0 := bez (x) (-1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair200 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (-1) (2) 3 h ok.three (by grind)
private theorem nzPair201 (x : R) (h : (2*x - 1) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair202 (x : R) (h : (2*x - 1) = 0) :
    ((1 - x) : R) ≠ 0 := bez (1 - x) (1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair203 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-2*x - 1) : R) ≠ 0 := bez (-2*x - 1) (-1) (-1) 2 h ok.two (by grind)
private theorem nzPair204 (x : R) (h : (2*x - 1) = 0) :
    ((-2*x) : R) ≠ 0 := bez (-2*x) (-1) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair205 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (-1) (-2) 3 h ok.three (by grind)
private theorem nzPair206 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (-1) (1) 3 h ok.three (by grind)
private theorem nzPair207 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-4*x - 3) : R) ≠ 0 := bez (-4*x - 3) (-2) (-1) 5 h ok.five (by grind)
private theorem nzPair208 (x : R) (h : (2*x - 1) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (-1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair209 (x : R) (h : (2*x - 1) = 0) :
    ((2*x^2 - 1) : R) ≠ 0 := bez (2*x^2 - 1) (2*x + 1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair210 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((3) : R) ≠ 0 := bez (3) (0) (1) 3 h ok.three (by grind)
private theorem nzPair211 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((3*x) : R) ≠ 0 := bez (3*x) (-3) (2) 3 h ok.three (by grind)
private theorem nzPair212 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-x - 2) : R) ≠ 0 := bez (-x - 2) (-1) (-2) 5 h ok.five (by grind)
private theorem nzPair213 (x : R) (h : (2*x - 1) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (1) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair214 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((x + 2) : R) ≠ 0 := bez (x + 2) (-1) (2) 5 h ok.five (by grind)
private theorem nzPair215 (x : R) (h : (2*x - 1) = 0) :
    ((4*x - 1) : R) ≠ 0 := bez (4*x - 1) (-2) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair216 (x : R) (h : (2*x - 1) = 0) :
    ((2*x^2 + 2*x - 1) : R) ≠ 0 := bez (2*x^2 + 2*x - 1) (-2*x - 3) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair217 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((4*x + 2) : R) ≠ 0 := bez (4*x + 2) (-2) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair218 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((-4*x^2 - 2*x) : R) ≠ 0 := bez (-4*x^2 - 2*x) (-2*x - 2) (-1) 2 h ok.two (by grind)
private theorem nzPair219 (x : R) (h : (2*x + 3) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair220 (x : R) (h : (2*x + 3) = 0) :
    ((-1) : R) ≠ 0 := bez (-1) (0) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair221 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair222 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair223 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-2) 3 h ok.three (by grind)
private theorem nzPair224 (x : R) (h : (2*x + 3) = 0) :
    ((x + 1) : R) ≠ 0 := bez (x + 1) (1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair225 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-3) : R) ≠ 0 := bez (-3) (0) (-1) 3 h ok.three (by grind)
private theorem nzPair226 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-2*x - 1) : R) ≠ 0 := bez (-2*x - 1) (1) (1) 2 h ok.two (by grind)
private theorem nzPair227 (x : R) (h : (2*x + 3) = 0) :
    ((-x - 1) : R) ≠ 0 := bez (-x - 1) (1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair228 (x : R) (h : (2*x + 3) = 0) :
    ((2*x + 2) : R) ≠ 0 := bez (2*x + 2) (1) (-1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair229 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-4*x - 3) : R) ≠ 0 := bez (-4*x - 3) (2) (1) 3 h ok.three (by grind)
private theorem nzPair230 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (2) 3 h ok.three (by grind)
private theorem nzPair231 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-2*x) : R) ≠ 0 := bez (-2*x) (1) (1) 3 h ok.three (by grind)
private theorem nzPair232 (x : R) (h : (2*x + 3) = 0) :
    ((-x - 2) : R) ≠ 0 := bez (-x - 2) (-1) (-2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair233 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((3) : R) ≠ 0 := bez (3) (0) (1) 3 h ok.three (by grind)
private theorem nzPair234 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((x - 1) : R) ≠ 0 := bez (x - 1) (1) (-2) 5 h ok.five (by grind)
private theorem nzPair235 (x : R) (h : (2*x + 3) = 0) :
    ((2*x + 4) : R) ≠ 0 := bez (2*x + 4) (-1) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair236 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (1) (1) 5 h ok.five (by grind)
private theorem nzPair237 (x : R) (h : (2*x + 3) = 0) :
    ((x + 2) : R) ≠ 0 := bez (x + 2) (-1) (2) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair238 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-3*x) : R) ≠ 0 := bez (-3*x) (3) (2) 9 h (nz9 ok) (by grind)
private theorem nzPair239 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((4*x + 2) : R) ≠ 0 := bez (4*x + 2) (2) (-1) 4 h (nz4 ok) (by grind)
private theorem nzPair240 (x : R) (ok : Good R) (h : (2*x + 3) = 0) :
    ((-4*x - 2) : R) ≠ 0 := bez (-4*x - 2) (2) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair241 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((2*x + 3) : R) ≠ 0 := bez (2*x + 3) (-1) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair242 (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    ((4*x^2 + 2*x) : R) ≠ 0 := bez (4*x^2 + 2*x) (-2*x - 2) (1) 2 h ok.two (by grind)
private theorem nzPair243 (x : R) (h : (x^2 - 2*x + 2) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair244 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair245 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (2 - x) 2 h ok.two (by grind)
private theorem nzPair246 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (x - 2) 2 h ok.two (by grind)
private theorem nzPair247 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2 - x) : R) ≠ 0 := bez (2 - x) (1) (x) 2 h ok.two (by grind)
private theorem nzPair248 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x + 2) : R) ≠ 0 := bez (x + 2) (1) (4 - x) 10 h (nz10 ok) (by grind)
private theorem nzPair249 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^2 + 2*x) : R) ≠ 0 := bez (-x^2 + 2*x) (1) (1) 2 h ok.two (by grind)
private theorem nzPair250 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2 - 2*x) : R) ≠ 0 := bez (2 - 2*x) (2) (x - 1) 2 h ok.two (by grind)
private theorem nzPair251 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^2) : R) ≠ 0 := bez (x^2) (x + 1) (1 - x) 2 h ok.two (by grind)
private theorem nzPair252 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^3 - 2*x^2) : R) ≠ 0 := bez (x^3 - 2*x^2) (-x^2 + 2*x + 2) (x - 2) 4 h (nz4 ok) (by grind)
private theorem nzPair253 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x - 2) : R) ≠ 0 := bez (x - 2) (1) (-x) 2 h ok.two (by grind)
private theorem nzPair254 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (2) (2 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair255 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2*x - 4) : R) ≠ 0 := bez (2*x - 4) (2) (-x) 4 h (nz4 ok) (by grind)
private theorem nzPair256 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((4 - x^2) : R) ≠ 0 := bez (4 - x^2) (x + 3) (x + 1) 10 h (nz10 ok) (by grind)
private theorem nzPair257 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^2 + 4*x - 4) : R) ≠ 0 := bez (-x^2 + 4*x - 4) (3 - x) (1 - x) 2 h ok.two (by grind)
private theorem nzPair258 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2*x^3 - 3*x^2 + 2*x) : R) ≠ 0 := bez (2*x^3 - 3*x^2 + 2*x) (2*x + 1) (-1) 2 h ok.two (by grind)
private theorem nzPair259 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^2 - x) : R) ≠ 0 := bez (x^2 - x) (x + 1) (-x) 2 h ok.two (by grind)
private theorem nzPair260 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^2 + x) : R) ≠ 0 := bez (-x^2 + x) (x + 1) (x) 2 h ok.two (by grind)
private theorem nzPair261 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^3 - 2*x^2 + x) : R) ≠ 0 := bez (x^3 - 2*x^2 + x) (-x^2 + 2*x + 1) (x - 2) 2 h ok.two (by grind)
private theorem nzPair262 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^2 + x + 2) : R) ≠ 0 := bez (-x^2 + x + 2) (x + 3) (x + 2) 10 h (nz10 ok) (by grind)
private theorem nzPair263 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((2*x^2 - 4*x) : R) ≠ 0 := bez (2*x^2 - 4*x) (2) (-1) 4 h (nz4 ok) (by grind)
private theorem nzPair264 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-2*x^2) : R) ≠ 0 := bez (-2*x^2) (2*x + 2) (x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair265 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^4 + x^3) : R) ≠ 0 := bez (-x^4 + x^3) (-x^3 + x^2 + 2*x + 2) (2 - x) 4 h (nz4 ok) (by grind)
private theorem nzPair266 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^3 - 3*x^2 + 4*x) : R) ≠ 0 := bez (x^3 - 3*x^2 + 4*x) (1 - x) (1) 2 h ok.two (by grind)
private theorem nzPair267 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((x^3 - 3*x^2 + 4) : R) ≠ 0 := bez (x^3 - 3*x^2 + 4) (-2*x^2 + 3*x + 7) (2*x - 1) 10 h (nz10 ok) (by grind)
private theorem nzPair268 (x : R) (ok : Good R) (h : (x^2 - 2*x + 2) = 0) :
    ((-x^3 + 3*x^2 - 4*x + 4) : R) ≠ 0 := bez (-x^3 + 3*x^2 - 4*x + 4) (x - 1) (1) 2 h ok.two (by grind)
private theorem nzPair269 (x : R) (h : (x^2 + 2*x + 2) = 0) :
    ((1) : R) ≠ 0 := bez (1) (0) (1) 1 h (Ne.symm (Field.zero_ne_one (α := R))) (by grind)
private theorem nzPair270 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((2) : R) ≠ 0 := bez (2) (0) (1) 2 h ok.two (by grind)
private theorem nzPair271 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x) : R) ≠ 0 := bez (x) (1) (-x - 2) 2 h ok.two (by grind)
private theorem nzPair272 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x) : R) ≠ 0 := bez (-x) (1) (x + 2) 2 h ok.two (by grind)
private theorem nzPair273 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((2 - x) : R) ≠ 0 := bez (2 - x) (1) (x + 4) 10 h (nz10 ok) (by grind)
private theorem nzPair274 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^2 + x) : R) ≠ 0 := bez (x^2 + x) (1 - x) (x) 2 h ok.two (by grind)
private theorem nzPair275 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^2) : R) ≠ 0 := bez (-x^2) (1 - x) (-x - 1) 2 h ok.two (by grind)
private theorem nzPair276 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^2 - 2*x) : R) ≠ 0 := bez (-x^2 - 2*x) (1) (1) 2 h ok.two (by grind)
private theorem nzPair277 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-2) : R) ≠ 0 := bez (-2) (0) (-1) 2 h ok.two (by grind)
private theorem nzPair278 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^2 - x) : R) ≠ 0 := bez (-x^2 - x) (1 - x) (-x) 2 h ok.two (by grind)
private theorem nzPair279 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-2*x - 2) : R) ≠ 0 := bez (-2*x - 2) (2) (x + 1) 2 h ok.two (by grind)
private theorem nzPair280 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^3 + 2*x^2) : R) ≠ 0 := bez (x^3 + 2*x^2) (-x^2 - 2*x + 2) (x + 2) 4 h (nz4 ok) (by grind)
private theorem nzPair281 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^2) : R) ≠ 0 := bez (x^2) (1 - x) (x + 1) 2 h ok.two (by grind)
private theorem nzPair282 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x - 2) : R) ≠ 0 := bez (-x - 2) (1) (x) 2 h ok.two (by grind)
private theorem nzPair283 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^2 - x - 2) : R) ≠ 0 := bez (-x^2 - x - 2) (-x - 1) (-x - 2) 2 h ok.two (by grind)
private theorem nzPair284 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-2*x^2 - 2*x) : R) ≠ 0 := bez (-2*x^2 - 2*x) (2 - 2*x) (-x) 4 h (nz4 ok) (by grind)
private theorem nzPair285 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((2*x) : R) ≠ 0 := bez (2*x) (2) (-x - 2) 4 h (nz4 ok) (by grind)
private theorem nzPair286 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^2 - 4) : R) ≠ 0 := bez (x^2 - 4) (3 - x) (x - 1) 10 h (nz10 ok) (by grind)
private theorem nzPair287 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^2 + 4*x + 4) : R) ≠ 0 := bez (x^2 + 4*x + 4) (x + 3) (-x - 1) 2 h ok.two (by grind)
private theorem nzPair288 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((2*x + 4) : R) ≠ 0 := bez (2*x + 4) (2) (-x) 4 h (nz4 ok) (by grind)
private theorem nzPair289 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-2*x^3 - 3*x^2 - 2*x) : R) ≠ 0 := bez (-2*x^3 - 3*x^2 - 2*x) (1 - 2*x) (-1) 2 h ok.two (by grind)
private theorem nzPair290 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^2 + x - 2) : R) ≠ 0 := bez (x^2 + x - 2) (3 - x) (x - 2) 10 h (nz10 ok) (by grind)
private theorem nzPair291 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((2*x^3 + 2*x^2) : R) ≠ 0 := bez (2*x^3 + 2*x^2) (2 - 2*x) (1) 4 h (nz4 ok) (by grind)
private theorem nzPair292 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-2*x^2) : R) ≠ 0 := bez (-2*x^2) (2 - 2*x) (-x - 1) 4 h (nz4 ok) (by grind)
private theorem nzPair293 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^3 - 3*x^2 - 4*x) : R) ≠ 0 := bez (-x^3 - 3*x^2 - 4*x) (x + 1) (1) 2 h ok.two (by grind)
private theorem nzPair294 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^4 + x^3) : R) ≠ 0 := bez (x^4 + x^3) (x^3 + x^2 - 2*x + 2) (-x - 2) 4 h (nz4 ok) (by grind)
private theorem nzPair295 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((-x^3 - 3*x^2 + 4) : R) ≠ 0 := bez (-x^3 - 3*x^2 + 4) (-2*x^2 - 3*x + 7) (-2*x - 1) 10 h (nz10 ok) (by grind)
private theorem nzPair296 (x : R) (ok : Good R) (h : (x^2 + 2*x + 2) = 0) :
    ((x^3 + 3*x^2 + 4*x + 4) : R) ≠ 0 := bez (x^3 + 3*x^2 + 4*x + 4) (-x - 1) (1) 2 h ok.two (by grind)
private theorem nz15 (ok : Good R) : (15:R) ≠ 0 := by
  rw [show (15:R) = 3*5 by grind]
  exact times ok.three ok.five
private theorem nzPair297 (x : R) (ok : Good R) (h : (-x^4 + 2*x^3 - x^2 + 4) = 0) :
    ((4*x^2 - 4*x + 4) : R) ≠ 0 := bez (4*x^2 - 4*x + 4) (4) (x^2 - x - 1) 12 h (nz12 ok) (by grind)
private theorem reject_J_00000 (x : R) (ok : Good R)
    (h : (-x^4 + 2*x^3 - x^2 + 4) = 0) : (4*x^2 - 4*x + 4) ≠ 0 := nzPair297 x ok h
private theorem nzPair298 (x : R) (ok : Good R) (h : (-x^4 + 2*x^3 - x^2 + 4) = 0) :
    ((-4*x^2 + 4*x + 4) : R) ≠ 0 := bez (-4*x^2 + 4*x + 4) (4) (-x^2 + x - 1) 12 h (nz12 ok) (by grind)
private theorem reject_J_00001 (x : R) (ok : Good R)
    (h : (-x^4 + 2*x^3 - x^2 + 4) = 0) : (-4*x^2 + 4*x + 4) ≠ 0 := nzPair298 x ok h
private theorem nzPair299 (x : R) (ok : Good R) (h : (-x^4 - 2*x^3 - x^2 + 4) = 0) :
    ((-4*x^2 - 4*x + 4) : R) ≠ 0 := bez (-4*x^2 - 4*x + 4) (4) (-x^2 - x - 1) 12 h (nz12 ok) (by grind)
private theorem reject_J_10010 (x : R) (ok : Good R)
    (h : (-x^4 - 2*x^3 - x^2 + 4) = 0) : (-4*x^2 - 4*x + 4) ≠ 0 := nzPair299 x ok h
private theorem nzPair300 (x : R) (ok : Good R) (h : (-x^4 - 2*x^3 - x^2 + 4) = 0) :
    ((4*x^2 + 4*x + 4) : R) ≠ 0 := bez (4*x^2 + 4*x + 4) (4) (x^2 + x - 1) 12 h (nz12 ok) (by grind)
private theorem reject_J_10011 (x : R) (ok : Good R)
    (h : (-x^4 - 2*x^3 - x^2 + 4) = 0) : (4*x^2 + 4*x + 4) ≠ 0 := nzPair300 x ok h
def check_B_0000 (x : R) : Prop :=
    (-x^4 + 2*x^3 + 2*x + 1) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((3 - x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((3 - x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x^2 + 1) : R) ≠ 0) ∧
      (((3 - x) : R) ≠ 0 ∨ ((-x^2 + 2*x + 1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x^2) : R) ≠ 0) ∧
      (((3*x - 1) : R) ≠ 0 ∨ ((x^2 + x) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-x^2 - x) : R) ≠ 0)
theorem B_0000 (x : R) (ok : Good R) :
    check_B_0000 x ↔ (x^2 - 2*x - 1) = 0 ∨ (x^2 + 1) = 0 := by
  unfold check_B_0000
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30⟩
    have eq0 : (-1) * (x^4 - 2*x^3 - 2*x - 1) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (x^2 - 2*x - 1) * (x^2 + 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have hf : (x^2 + 1) = 0 := by grind
    exact Or.inr hf
  · rintro (h|h)
    · refine ⟨?_,
        nzPair0 x h,
        Or.inr (nzPair0 x h),
        Or.inr (nzPair0 x h),
        Or.inl (nzPair0 x h),
        Or.inl (nzPair0 x h),
        Or.inr (nzPair1 x h),
        Or.inr (nzPair1 x h),
        Or.inl (nzPair0 x h),
        Or.inl (nzPair0 x h),
        Or.inl (nzPair2 x ok h),
        Or.inr (nzPair3 x ok h),
        nzPair3 x ok h,
        Or.inl (nzPair4 x ok h),
        Or.inr (nzPair4 x ok h),
        Or.inr (nzPair5 x ok h),
        Or.inl (nzPair2 x ok h),
        Or.inr (nzPair5 x ok h),
        Or.inr (nzPair2 x ok h),
        Or.inl (nzPair4 x ok h),
        Or.inl (nzPair6 x ok h),
        nzPair1 x h,
        Or.inl (nzPair4 x ok h),
        Or.inl (nzPair7 x ok h),
        Or.inr (nzPair1 x h),
        Or.inr (nzPair8 x h),
        Or.inr (nzPair1 x h),
        Or.inr (nzPair8 x h),
        Or.inr (nzPair9 x h),
        Or.inr (nzPair10 x h),
        Or.inr (nzPair11 x ok h),
        Or.inr (nzPair12 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair13 x h,
        Or.inr (nzPair13 x h),
        Or.inr (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inr (nzPair14 x h),
        Or.inr (nzPair14 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair15 x ok h),
        Or.inr (nzPair16 x ok h),
        nzPair16 x ok h,
        Or.inl (nzPair17 x ok h),
        Or.inr (nzPair17 x ok h),
        Or.inl (nzPair15 x ok h),
        Or.inl (nzPair15 x ok h),
        Or.inl (nzPair17 x ok h),
        Or.inr (nzPair15 x ok h),
        Or.inl (nzPair17 x ok h),
        Or.inr (nzPair18 x ok h),
        nzPair14 x h,
        Or.inl (nzPair17 x ok h),
        Or.inl (nzPair19 x ok h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inr (nzPair14 x h),
        Or.inr (nzPair20 x h),
        Or.inr (nzPair21 x h),
        Or.inr (nzPair22 x h),
        Or.inr (nzPair23 x ok h),
        Or.inl (nzPair24 x ok h)⟩
      grind
theorem B_0000_distinct (x : R) (ok : Good R) (h : (x^2 - 2*x - 1) = 0) :
    (x^2 + 1) ≠ 0 := nzPair25 x ok h
theorem count_B_0000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_B_0000 = (1+Roots.chi (2:R)) + (1+Roots.chi (-1:R)) := by
  have n0 : Tally.size l (fun x => (x^2 - 2*x - 1)=0) = (1+Roots.chi (2:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(-2)*x+(-1)=0) ?_) (Tally.mono l nd full ok.two (-2) (-1) 2 (2) ok.two (by grind))
    intro x; grind
  have n1 : Tally.size l (fun x => (x^2 + 1)=0) = (1+Roots.chi (-1:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(0)*x+(1)=0) ?_) (Tally.mono l nd full ok.two (0) (1) 2 (-1) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => B_0000 x ok)]
  rw [Tally.union l _ _ (fun x => B_0000_distinct x ok), n0, n1]
def check_B_1000 (x : R) : Prop :=
    (-x^4 - 2*x^3 - 2*x + 1) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((x + 3) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((x + 3) : R) ≠ 0 ∨ ((x^2 + 2*x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x^2 - 1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((-x) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x^2) : R) ≠ 0) ∧
      (((3*x + 1) : R) ≠ 0 ∨ ((x^2 - x) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x^2 + x) : R) ≠ 0)
theorem B_1000 (x : R) (ok : Good R) :
    check_B_1000 x ↔ (x^2 + 1) = 0 ∨ (x^2 + 2*x - 1) = 0 := by
  unfold check_B_1000
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30⟩
    have eq0 : (-1) * (x^4 + 2*x^3 + 2*x - 1) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (x^2 + 1) * (x^2 + 2*x - 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have hf : (x^2 + 2*x - 1) = 0 := by grind
    exact Or.inr hf
  · rintro (h|h)
    · refine ⟨?_,
        nzPair13 x h,
        Or.inr (nzPair26 x h),
        Or.inr (nzPair26 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inr (nzPair14 x h),
        Or.inr (nzPair14 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair15 x ok h),
        Or.inr (nzPair17 x ok h),
        nzPair17 x ok h,
        Or.inr (nzPair16 x ok h),
        Or.inr (nzPair16 x ok h),
        Or.inl (nzPair15 x ok h),
        Or.inr (nzPair27 x ok h),
        Or.inr (nzPair27 x ok h),
        Or.inl (nzPair19 x ok h),
        Or.inr (nzPair28 x ok h),
        Or.inl (nzPair19 x ok h),
        nzPair14 x h,
        Or.inl (nzPair17 x ok h),
        Or.inl (nzPair19 x ok h),
        Or.inl (nzPair13 x h),
        Or.inl (nzPair13 x h),
        Or.inr (nzPair20 x h),
        Or.inr (nzPair14 x h),
        Or.inr (nzPair21 x h),
        Or.inr (nzPair22 x h),
        Or.inr (nzPair29 x ok h),
        Or.inl (nzPair19 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair30 x h,
        Or.inr (nzPair31 x h),
        Or.inr (nzPair31 x h),
        Or.inl (nzPair30 x h),
        Or.inl (nzPair30 x h),
        Or.inr (nzPair32 x h),
        Or.inr (nzPair32 x h),
        Or.inl (nzPair30 x h),
        Or.inl (nzPair30 x h),
        Or.inl (nzPair33 x ok h),
        Or.inr (nzPair34 x ok h),
        nzPair34 x ok h,
        Or.inr (nzPair35 x ok h),
        Or.inr (nzPair35 x ok h),
        Or.inr (nzPair36 x ok h),
        Or.inr (nzPair37 x ok h),
        Or.inr (nzPair37 x ok h),
        Or.inr (nzPair36 x ok h),
        Or.inl (nzPair38 x ok h),
        Or.inl (nzPair39 x ok h),
        nzPair32 x h,
        Or.inl (nzPair34 x ok h),
        Or.inl (nzPair39 x ok h),
        Or.inr (nzPair32 x h),
        Or.inr (nzPair40 x h),
        Or.inr (nzPair40 x h),
        Or.inr (nzPair32 x h),
        Or.inr (nzPair41 x h),
        Or.inr (nzPair42 x h),
        Or.inr (nzPair43 x ok h),
        Or.inl (nzPair39 x ok h)⟩
      grind
theorem B_1000_distinct (x : R) (ok : Good R) (h : (x^2 + 1) = 0) :
    (x^2 + 2*x - 1) ≠ 0 := nzPair28 x ok h
theorem count_B_1000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_B_1000 = (1+Roots.chi (-1:R)) + (1+Roots.chi (2:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + 1)=0) = (1+Roots.chi (-1:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(0)*x+(1)=0) ?_) (Tally.mono l nd full ok.two (0) (1) 2 (-1) ok.two (by grind))
    intro x; grind
  have n1 : Tally.size l (fun x => (x^2 + 2*x - 1)=0) = (1+Roots.chi (2:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(2)*x+(-1)=0) ?_) (Tally.mono l nd full ok.two (2) (-1) 2 (2) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => B_1000 x ok)]
  rw [Tally.union l _ _ (fun x => B_1000_distinct x ok), n0, n1]
def check_D_0000 (x : R) : Prop :=
    (-x^4 + 2*x^3 - x^2 + 4) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0)
theorem D_0000 (x : R) (ok : Good R) :
    check_D_0000 x ↔ (x^2 - x + 2) = 0 := by
  unfold check_D_0000
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29⟩
    have eq0 : (-1) * (x^4 - 2*x^3 + x^2 - 4) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (x - 2) * (x^3 + x + 2) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r16
      grind
    have eq2 : (x + 1) * (x^2 - x + 2) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r23
      grind
    have hf : (x^2 - x + 2) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair44 x h,
      Or.inr (nzPair44 x h),
      Or.inr (nzPair44 x h),
      Or.inl (nzPair44 x h),
      Or.inl (nzPair44 x h),
      Or.inr (nzPair44 x h),
      Or.inr (nzPair44 x h),
      Or.inr (nzPair45 x ok h),
      Or.inl (nzPair46 x ok h),
      Or.inr (nzPair45 x ok h),
      Or.inl (nzPair47 x ok h),
      nzPair48 x ok h,
      Or.inr (nzPair45 x ok h),
      Or.inr (nzPair45 x ok h),
      Or.inl (nzPair46 x ok h),
      Or.inl (nzPair46 x ok h),
      Or.inr (nzPair49 x ok h),
      Or.inl (nzPair50 x ok h),
      Or.inl (nzPair51 x ok h),
      Or.inl (nzPair52 x ok h),
      nzPair53 x ok h,
      Or.inl (nzPair45 x ok h),
      Or.inl (nzPair54 x ok h),
      Or.inl (nzPair54 x ok h),
      Or.inl (nzPair45 x ok h),
      Or.inr (nzPair54 x ok h),
      Or.inr (nzPair55 x ok h),
      Or.inl (nzPair56 x ok h),
      Or.inl (nzPair57 x ok h),
      Or.inr (nzPair58 x ok h)⟩
    grind
theorem count_D_0000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_D_0000 = (1+Roots.chi (-7:R)) := by
  have n0 : Tally.size l (fun x => (x^2 - x + 2)=0) = (1+Roots.chi (-7:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(-1)*x+(2)=0) ?_) (Tally.mono l nd full ok.two (-1) (2) 1 (-7) (Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    intro x; grind
  rw [Tally.same l (fun x => D_0000 x ok)]
  exact n0
def check_D_1001 (x : R) : Prop :=
    (-x^4 - 2*x^3 - x^2 + 4) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0)
theorem D_1001 (x : R) (ok : Good R) :
    check_D_1001 x ↔ (x^2 + x + 2) = 0 := by
  unfold check_D_1001
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29⟩
    have eq0 : (-1) * (x^4 + 2*x^3 + x^2 - 4) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (x - 1) * (x^3 + 3*x^2 + 4*x + 4) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r23
      grind
    have eq2 : (x + 2) * (x^2 + x + 2) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r16
      grind
    have hf : (x^2 + x + 2) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair59 x h,
      Or.inr (nzPair60 x h),
      Or.inr (nzPair60 x h),
      Or.inl (nzPair59 x h),
      Or.inl (nzPair59 x h),
      Or.inr (nzPair59 x h),
      Or.inr (nzPair59 x h),
      Or.inr (nzPair61 x ok h),
      Or.inl (nzPair62 x ok h),
      Or.inl (nzPair63 x ok h),
      Or.inr (nzPair61 x ok h),
      nzPair64 x ok h,
      Or.inr (nzPair61 x ok h),
      Or.inr (nzPair61 x ok h),
      Or.inl (nzPair62 x ok h),
      Or.inl (nzPair62 x ok h),
      Or.inr (nzPair65 x ok h),
      Or.inl (nzPair66 x ok h),
      Or.inl (nzPair67 x ok h),
      Or.inl (nzPair68 x ok h),
      nzPair63 x ok h,
      Or.inr (nzPair69 x ok h),
      Or.inr (nzPair69 x ok h),
      Or.inr (nzPair70 x ok h),
      Or.inl (nzPair71 x ok h),
      Or.inl (nzPair61 x ok h),
      Or.inr (nzPair70 x ok h),
      Or.inl (nzPair72 x ok h),
      Or.inr (nzPair73 x ok h),
      Or.inl (nzPair74 x ok h)⟩
    grind
theorem count_D_1001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_D_1001 = (1+Roots.chi (-7:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + x + 2)=0) = (1+Roots.chi (-7:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(1)*x+(2)=0) ?_) (Tally.mono l nd full ok.two (1) (2) 1 (-7) (Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    intro x; grind
  rw [Tally.same l (fun x => D_1001 x ok)]
  exact n0
def check_F_00000 (x : R) : Prop :=
    (x^6 - 8*x^5 + 21*x^4 - 24*x^3 + 11*x^2 - 1) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((1 - x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 6*x + 1) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x + 5) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0) ∧
      (((-x^2 + 3*x) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((-x^2 + x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((-x^2 + 3*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + x + 2) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((-2*x^2 + 3*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - 2*x + 1) : R) ≠ 0) ∧
      (((x^3 - 4*x^2 + x + 2) : R) ≠ 0 ∨ ((x^2 - 6*x + 5) : R) ≠ 0) ∧
      (((x^3 - 3*x - 2) : R) ≠ 0 ∨ ((2*x - 6) : R) ≠ 0) ∧
      (((x^3 - 2*x^2 - 3*x) : R) ≠ 0 ∨ ((2*x^2 - 6*x) : R) ≠ 0)
theorem F_00000 (x : R) (ok : Good R) :
    check_F_00000 x ↔ (x^2 - 4*x - 1) = 0 := by
  unfold check_F_00000
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42⟩
    have eq0 : (x - 1) * (x^5 - 7*x^4 + 14*x^3 - 10*x^2 + x + 1) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · have bad := r10
      grind
    have eq1 : (x - 1) * (x^4 - 6*x^3 + 8*x^2 - 2*x - 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r10
      grind
    have eq2 : (x - 1) * (x^3 - 5*x^2 + 3*x + 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r10
      grind
    have eq3 : (x - 1) * (x^2 - 4*x - 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r10
      grind
    have hf : (x^2 - 4*x - 1) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair75 x h,
      Or.inr (nzPair75 x h),
      Or.inr (nzPair75 x h),
      Or.inl (nzPair75 x h),
      Or.inl (nzPair75 x h),
      Or.inr (nzPair75 x h),
      Or.inr (nzPair75 x h),
      Or.inl (nzPair76 x h),
      Or.inl (nzPair76 x h),
      Or.inr (nzPair77 x ok h),
      Or.inl (nzPair78 x ok h),
      nzPair79 x ok h,
      Or.inl (nzPair77 x ok h),
      Or.inl (nzPair80 x ok h),
      Or.inr (nzPair81 x ok h),
      Or.inl (nzPair82 x ok h),
      Or.inl (nzPair77 x ok h),
      Or.inl (nzPair80 x ok h),
      Or.inl (nzPair83 x ok h),
      Or.inr (nzPair82 x ok h),
      nzPair84 x ok h,
      Or.inr (nzPair81 x ok h),
      Or.inr (nzPair81 x ok h),
      Or.inl (nzPair82 x ok h),
      Or.inr (nzPair85 x ok h),
      Or.inr (nzPair86 x ok h),
      Or.inr (nzPair85 x ok h),
      Or.inl (nzPair87 x ok h),
      Or.inr (nzPair85 x ok h),
      Or.inl (nzPair88 x ok h),
      Or.inl (nzPair89 x ok h),
      nzPair78 x ok h,
      Or.inr (nzPair81 x ok h),
      Or.inr (nzPair81 x ok h),
      Or.inr (nzPair77 x ok h),
      Or.inl (nzPair83 x ok h),
      Or.inr (nzPair77 x ok h),
      Or.inr (nzPair90 x ok h),
      Or.inl (nzPair91 x ok h),
      Or.inl (nzPair92 x ok h),
      Or.inr (nzPair93 x ok h),
      Or.inr (nzPair94 x ok h),
      Or.inr (nzPair95 x ok h)⟩
    grind
theorem count_F_00000 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_F_00000 = (1+Roots.chi (5:R)) := by
  have n0 : Tally.size l (fun x => (x^2 - 4*x - 1)=0) = (1+Roots.chi (5:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(-4)*x+(-1)=0) ?_) (Tally.mono l nd full ok.two (-4) (-1) 2 (5) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => F_00000 x ok)]
  exact n0
def check_F_00001 (x : R) : Prop :=
    (x^6 - 4*x^5 + 9*x^4 - 16*x^3 + 19*x^2 - 12*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((1 - x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 6*x + 1) : R) ≠ 0) ∧
      (((2*x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x + 5) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0) ∧
      (((-x^2 + x - 2) : R) ≠ 0 ∨ ((-x - 1) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-x - 1) : R) ≠ 0) ∧
      (((-x^2 - 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((-x^2 + x - 2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x^2 + x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((x^3 + x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x - 3) : R) ≠ 0) ∧
      (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - 2*x + 1) : R) ≠ 0) ∧
      (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((6*x - 2) : R) ≠ 0) ∧
      (((x^3 + x + 2) : R) ≠ 0 ∨ ((2*x^2 - 2*x + 4) : R) ≠ 0)
theorem F_00001 (x : R) (ok : Good R) :
    check_F_00001 x ↔ (x^2 + 3) = 0 := by
  unfold check_F_00001
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43⟩
    have eq0 : (x - 1) * (x^5 - 3*x^4 + 6*x^3 - 10*x^2 + 9*x - 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · have bad := r10
      grind
    have eq1 : (x - 1) * (x^4 - 2*x^3 + 4*x^2 - 6*x + 3) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r10
      grind
    have eq2 : (x - 1) * (x^3 - x^2 + 3*x - 3) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r10
      grind
    have eq3 : (x - 1) * (x^2 + 3) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r10
      grind
    have hf : (x^2 + 3) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair96 x h,
      Or.inr (nzPair96 x h),
      Or.inr (nzPair96 x h),
      Or.inl (nzPair96 x h),
      Or.inl (nzPair96 x h),
      Or.inr (nzPair96 x h),
      Or.inr (nzPair96 x h),
      Or.inr (nzPair97 x ok h),
      Or.inl (nzPair98 x ok h),
      Or.inr (nzPair97 x ok h),
      Or.inl (nzPair99 x ok h),
      nzPair100 x ok h,
      Or.inl (nzPair97 x ok h),
      Or.inr (nzPair97 x ok h),
      Or.inl (nzPair101 x ok h),
      Or.inl (nzPair101 x ok h),
      Or.inl (nzPair97 x ok h),
      Or.inr (nzPair101 x ok h),
      Or.inr (nzPair102 x ok h),
      Or.inl (nzPair103 x ok h),
      nzPair104 x ok h,
      Or.inr (nzPair102 x ok h),
      Or.inl (nzPair105 x ok h),
      Or.inl (nzPair101 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inr (nzPair107 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inl (nzPair108 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inl (nzPair109 x ok h),
      Or.inr (nzPair110 x ok h),
      nzPair99 x ok h,
      Or.inr (nzPair104 x ok h),
      Or.inr (nzPair104 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inl (nzPair112 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair113 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair113 x ok h),
      Or.inl (nzPair114 x ok h),
      Or.inr (nzPair115 x ok h),
      Or.inl (nzPair116 x ok h),
      Or.inl (nzPair117 x ok h)⟩
    grind
theorem count_F_00001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_F_00001 = (1+Roots.chi (-3:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + 3)=0) = (1+Roots.chi (-3:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(0)*x+(3)=0) ?_) (Tally.mono l nd full ok.two (0) (3) 2 (-3) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => F_00001 x ok)]
  exact n0
def check_F_10110 (x : R) : Prop :=
    (x^6 + 4*x^5 + 9*x^4 + 16*x^3 + 19*x^2 + 12*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-x^2 + 2*x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x + 5) : R) ≠ 0) ∧
      (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 + 6*x + 1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0) ∧
      (((x^2 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + x + 2) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((x^2 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((x^2 + x + 2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2*x^2 + x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 + 2*x + 1) : R) ≠ 0) ∧
      (((x^3 + x + 2) : R) ≠ 0 ∨ ((x^2 - 2*x - 3) : R) ≠ 0) ∧
      (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((-6*x - 2) : R) ≠ 0) ∧
      (((x^3 + x - 2) : R) ≠ 0 ∨ ((2*x^2 + 2*x + 4) : R) ≠ 0)
theorem F_10110 (x : R) (ok : Good R) :
    check_F_10110 x ↔ (x^2 + 3) = 0 := by
  unfold check_F_10110
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43⟩
    have eq0 : (x + 1) * (x^5 + 3*x^4 + 6*x^3 + 10*x^2 + 9*x + 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · have bad := r9
      grind
    have eq1 : (x + 1) * (x^4 + 2*x^3 + 4*x^2 + 6*x + 3) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r9
      grind
    have eq2 : (x + 1) * (x^3 + x^2 + 3*x + 3) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r9
      grind
    have eq3 : (x + 1) * (x^2 + 3) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r9
      grind
    have hf : (x^2 + 3) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair96 x h,
      Or.inr (nzPair118 x h),
      Or.inr (nzPair118 x h),
      Or.inl (nzPair96 x h),
      Or.inl (nzPair96 x h),
      Or.inr (nzPair96 x h),
      Or.inr (nzPair96 x h),
      Or.inr (nzPair97 x ok h),
      Or.inl (nzPair98 x ok h),
      Or.inl (nzPair101 x ok h),
      Or.inr (nzPair97 x ok h),
      nzPair101 x ok h,
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair99 x ok h),
      Or.inl (nzPair100 x ok h),
      Or.inl (nzPair97 x ok h),
      Or.inr (nzPair99 x ok h),
      Or.inl (nzPair103 x ok h),
      Or.inr (nzPair119 x ok h),
      nzPair99 x ok h,
      Or.inl (nzPair120 x ok h),
      Or.inr (nzPair121 x ok h),
      Or.inl (nzPair99 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inr (nzPair105 x ok h),
      Or.inl (nzPair122 x ok h),
      Or.inr (nzPair106 x ok h),
      Or.inl (nzPair120 x ok h),
      Or.inl (nzPair123 x ok h),
      nzPair104 x ok h,
      Or.inr (nzPair99 x ok h),
      Or.inr (nzPair99 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inl (nzPair103 x ok h),
      Or.inr (nzPair124 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair111 x ok h),
      Or.inr (nzPair124 x ok h),
      Or.inr (nzPair125 x ok h),
      Or.inl (nzPair117 x ok h),
      Or.inl (nzPair126 x ok h),
      Or.inl (nzPair114 x ok h)⟩
    grind
theorem count_F_10110 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_F_10110 = (1+Roots.chi (-3:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + 3)=0) = (1+Roots.chi (-3:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(0)*x+(3)=0) ?_) (Tally.mono l nd full ok.two (0) (3) 2 (-3) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => F_10110 x ok)]
  exact n0
def check_F_10111 (x : R) : Prop :=
    (x^6 + 8*x^5 + 21*x^4 + 24*x^3 + 11*x^2 - 1) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-x^2 + 2*x - 1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((2*x - 2) : R) ≠ 0 ∨ ((x^2 + 2*x + 5) : R) ≠ 0) ∧
      (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 + 6*x + 1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0) ∧
      (((x^2 + x - 2) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((x^2 + 3*x) : R) ≠ 0 ∨ ((x + 3) : R) ≠ 0) ∧
      (((x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((x^2 + x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((x^2 + 3*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x^2 + 3*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((x^3 + 4*x^2 + x - 2) : R) ≠ 0 ∨ ((x^2 + 6*x + 5) : R) ≠ 0) ∧
      (((x^3 + 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 + 2*x + 1) : R) ≠ 0) ∧
      (((x^3 - 3*x + 2) : R) ≠ 0 ∨ ((-2*x - 6) : R) ≠ 0) ∧
      (((x^3 + 2*x^2 - 3*x) : R) ≠ 0 ∨ ((2*x^2 + 6*x) : R) ≠ 0)
theorem F_10111 (x : R) (ok : Good R) :
    check_F_10111 x ↔ (x^2 + 4*x - 1) = 0 := by
  unfold check_F_10111
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42⟩
    have eq0 : (x + 1) * (x^5 + 7*x^4 + 14*x^3 + 10*x^2 + x - 1) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · have bad := r9
      grind
    have eq1 : (x + 1) * (x^4 + 6*x^3 + 8*x^2 + 2*x - 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r9
      grind
    have eq2 : (x + 1) * (x^3 + 5*x^2 + 3*x - 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r9
      grind
    have eq3 : (x + 1) * (x^2 + 4*x - 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r9
      grind
    have hf : (x^2 + 4*x - 1) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair127 x h,
      Or.inr (nzPair128 x h),
      Or.inr (nzPair128 x h),
      Or.inl (nzPair127 x h),
      Or.inl (nzPair127 x h),
      Or.inr (nzPair127 x h),
      Or.inr (nzPair127 x h),
      Or.inl (nzPair129 x h),
      Or.inl (nzPair129 x h),
      Or.inl (nzPair130 x ok h),
      Or.inr (nzPair131 x ok h),
      nzPair130 x ok h,
      Or.inr (nzPair132 x ok h),
      Or.inl (nzPair133 x ok h),
      Or.inr (nzPair134 x ok h),
      Or.inr (nzPair135 x ok h),
      Or.inl (nzPair131 x ok h),
      Or.inl (nzPair133 x ok h),
      Or.inr (nzPair134 x ok h),
      Or.inl (nzPair136 x ok h),
      nzPair134 x ok h,
      Or.inr (nzPair137 x ok h),
      Or.inr (nzPair137 x ok h),
      Or.inl (nzPair134 x ok h),
      Or.inr (nzPair138 x ok h),
      Or.inr (nzPair138 x ok h),
      Or.inr (nzPair139 x ok h),
      Or.inl (nzPair140 x ok h),
      Or.inr (nzPair138 x ok h),
      Or.inl (nzPair141 x ok h),
      Or.inr (nzPair142 x ok h),
      nzPair143 x ok h,
      Or.inr (nzPair137 x ok h),
      Or.inr (nzPair137 x ok h),
      Or.inr (nzPair131 x ok h),
      Or.inl (nzPair144 x ok h),
      Or.inr (nzPair145 x ok h),
      Or.inr (nzPair131 x ok h),
      Or.inl (nzPair146 x ok h),
      Or.inr (nzPair147 x ok h),
      Or.inl (nzPair148 x ok h),
      Or.inr (nzPair149 x ok h),
      Or.inr (nzPair150 x ok h)⟩
    grind
theorem count_F_10111 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_F_10111 = (1+Roots.chi (5:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + 4*x - 1)=0) = (1+Roots.chi (5:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(4)*x+(-1)=0) ?_) (Tally.mono l nd full ok.two (4) (-1) 2 (5) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => F_10111 x ok)]
  exact n0
def check_G_00001 (x : R) : Prop :=
    (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((1 - 2*x) : R) ≠ 0) ∧
      (((2 - 3*x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2 - 3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((1 - 4*x) : R) ≠ 0) ∧
      (((3*x - 2) : R) ≠ 0 ∨ ((4*x - 3) : R) ≠ 0) ∧
      (((1 - 2*x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 - 2*x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2 - x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((2 - x) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-3*x) : R) ≠ 0 ∨ ((-4*x - 1) : R) ≠ 0) ∧
      (((x - 2) : R) ≠ 0 ∨ ((4*x - 5) : R) ≠ 0) ∧
      (((-2*x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((2 - 4*x) : R) ≠ 0 ∨ ((4 - 8*x) : R) ≠ 0) ∧
      (((-4*x^2 + 2*x) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0)
theorem G_00001 (x : R) (ok : Good R) :
    check_G_00001 x ↔ (2*x - 3) = 0 ∨ (2*x + 1) = 0 := by
  unfold check_G_00001
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41⟩
    have eq0 : (-1) * (16*x^4 - 32*x^3 + 8*x^2 + 8*x - 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (2*x - 3) * (8*x^3 - 4*x^2 - 2*x + 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have eq2 : (2*x + 1) * (4*x^2 - 4*x + 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · exact Or.inr hf
    have eq3 : (2*x - 1) * (2*x - 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r19
      grind
    have hf : (2*x - 1) = 0 := by grind
    have bad := r19
    grind
  · rintro (h|h)
    · refine ⟨?_,
        nzPair151 x h,
        Or.inr (nzPair151 x h),
        Or.inr (nzPair151 x h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair151 x h),
        nzPair152 x h,
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair153 x ok h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair153 x ok h),
        Or.inr (nzPair151 x h),
        Or.inl (nzPair154 x h),
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair155 x ok h),
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair154 x h),
        Or.inl (nzPair156 x h),
        Or.inr (nzPair157 x ok h),
        nzPair158 x ok h,
        Or.inr (nzPair151 x h),
        Or.inr (nzPair151 x h),
        Or.inr (nzPair159 x h),
        Or.inl (nzPair156 x h),
        Or.inr (nzPair159 x h),
        Or.inr (nzPair160 x ok h),
        Or.inl (nzPair161 x ok h),
        Or.inr (nzPair162 x ok h),
        Or.inr (nzPair159 x h),
        Or.inr (nzPair160 x ok h),
        Or.inl (nzPair163 x h),
        Or.inr (nzPair164 x ok h),
        Or.inr (nzPair165 x h),
        Or.inr (nzPair166 x ok h),
        Or.inr (nzPair165 x h),
        Or.inr (nzPair166 x ok h),
        Or.inl (nzPair167 x ok h),
        Or.inr (nzPair168 x h),
        Or.inl (nzPair169 x h),
        Or.inr (nzPair166 x ok h),
        Or.inl (nzPair170 x ok h),
        Or.inr (nzPair170 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair171 x h,
        Or.inr (nzPair171 x h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair171 x h),
        nzPair172 x h,
        Or.inr (nzPair173 x ok h),
        Or.inl (nzPair173 x ok h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair173 x ok h),
        Or.inl (nzPair174 x h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair175 x h),
        Or.inl (nzPair175 x h),
        Or.inl (nzPair174 x h),
        Or.inl (nzPair176 x ok h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair177 x h),
        nzPair178 x ok h,
        Or.inr (nzPair171 x h),
        Or.inr (nzPair171 x h),
        Or.inr (nzPair179 x ok h),
        Or.inr (nzPair180 x h),
        Or.inr (nzPair179 x ok h),
        Or.inr (nzPair180 x h),
        Or.inl (nzPair181 x h),
        Or.inr (nzPair182 x ok h),
        Or.inl (nzPair183 x h),
        Or.inr (nzPair180 x h),
        Or.inr (nzPair184 x ok h),
        Or.inr (nzPair184 x ok h),
        Or.inl (nzPair174 x h),
        Or.inr (nzPair185 x h),
        Or.inr (nzPair186 x ok h),
        Or.inr (nzPair185 x h),
        Or.inr (nzPair187 x h),
        Or.inl (nzPair188 x ok h),
        Or.inl (nzPair189 x h),
        Or.inr (nzPair185 x h),
        Or.inl (nzPair190 x ok h),
        Or.inl (nzPair191 x ok h)⟩
      grind
theorem G_00001_distinct (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    (2*x + 1) ≠ 0 := nzPair192 x ok h
theorem count_G_00001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_G_00001 = 1 + 1 := by
  have n0 : Tally.size l (fun x => (2*x - 3)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(-3)=0) ?_) (Tally.linear l nd full 2 (-3) ok.two)
    intro x; grind
  have n1 : Tally.size l (fun x => (2*x + 1)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(1)=0) ?_) (Tally.linear l nd full 2 (1) ok.two)
    intro x; grind
  rw [Tally.same l (fun x => G_00001 x ok)]
  rw [Tally.union l _ _ (fun x => G_00001_distinct x ok), n0, n1]
def check_G_00010 (x : R) : Prop :=
    (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((1 - 2*x) : R) ≠ 0) ∧
      (((2 - x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((2 - x) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-3*x) : R) ≠ 0 ∨ ((-4*x - 1) : R) ≠ 0) ∧
      (((x - 2) : R) ≠ 0 ∨ ((4*x - 5) : R) ≠ 0) ∧
      (((-2*x^2 + 2*x + 1) : R) ≠ 0 ∨ ((4 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 + 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((2 - 3*x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2 - 3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((1 - 4*x) : R) ≠ 0) ∧
      (((3*x - 2) : R) ≠ 0 ∨ ((4*x - 3) : R) ≠ 0) ∧
      (((1 - 2*x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 - 2*x + 1) : R) ≠ 0 ∨ ((2*x) : R) ≠ 0) ∧
      (((2 - 4*x) : R) ≠ 0 ∨ ((4 - 8*x) : R) ≠ 0) ∧
      (((4*x^2 - 2*x) : R) ≠ 0 ∨ ((4*x - 2) : R) ≠ 0)
theorem G_00010 (x : R) (ok : Good R) :
    check_G_00010 x ↔ (2*x - 3) = 0 ∨ (2*x + 1) = 0 := by
  unfold check_G_00010
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41⟩
    have eq0 : (-1) * (16*x^4 - 32*x^3 + 8*x^2 + 8*x - 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (2*x - 3) * (8*x^3 - 4*x^2 - 2*x + 1) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have eq2 : (2*x + 1) * (4*x^2 - 4*x + 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · exact Or.inr hf
    have eq3 : (2*x - 1) * (2*x - 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r19
      grind
    have hf : (2*x - 1) = 0 := by grind
    have bad := r19
    grind
  · rintro (h|h)
    · refine ⟨?_,
        nzPair151 x h,
        Or.inr (nzPair151 x h),
        Or.inr (nzPair151 x h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair151 x h),
        nzPair152 x h,
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair153 x ok h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair151 x h),
        Or.inl (nzPair153 x ok h),
        Or.inr (nzPair151 x h),
        Or.inl (nzPair154 x h),
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair155 x ok h),
        Or.inr (nzPair153 x ok h),
        Or.inl (nzPair154 x h),
        Or.inl (nzPair156 x h),
        Or.inr (nzPair157 x ok h),
        nzPair158 x ok h,
        Or.inl (nzPair163 x h),
        Or.inr (nzPair164 x ok h),
        Or.inr (nzPair165 x h),
        Or.inr (nzPair166 x ok h),
        Or.inr (nzPair165 x h),
        Or.inr (nzPair166 x ok h),
        Or.inl (nzPair167 x ok h),
        Or.inr (nzPair168 x h),
        Or.inl (nzPair169 x h),
        Or.inr (nzPair166 x ok h),
        Or.inr (nzPair151 x h),
        Or.inr (nzPair151 x h),
        Or.inr (nzPair159 x h),
        Or.inl (nzPair156 x h),
        Or.inr (nzPair159 x h),
        Or.inr (nzPair160 x ok h),
        Or.inl (nzPair161 x ok h),
        Or.inr (nzPair162 x ok h),
        Or.inr (nzPair159 x h),
        Or.inr (nzPair160 x ok h),
        Or.inl (nzPair170 x ok h),
        Or.inr (nzPair193 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair171 x h,
        Or.inr (nzPair171 x h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair171 x h),
        nzPair172 x h,
        Or.inr (nzPair173 x ok h),
        Or.inl (nzPair173 x ok h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair171 x h),
        Or.inl (nzPair173 x ok h),
        Or.inl (nzPair174 x h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair175 x h),
        Or.inl (nzPair175 x h),
        Or.inl (nzPair174 x h),
        Or.inl (nzPair176 x ok h),
        Or.inr (nzPair171 x h),
        Or.inl (nzPair177 x h),
        nzPair178 x ok h,
        Or.inr (nzPair184 x ok h),
        Or.inr (nzPair184 x ok h),
        Or.inl (nzPair174 x h),
        Or.inr (nzPair185 x h),
        Or.inr (nzPair186 x ok h),
        Or.inr (nzPair185 x h),
        Or.inr (nzPair187 x h),
        Or.inl (nzPair188 x ok h),
        Or.inl (nzPair189 x h),
        Or.inr (nzPair185 x h),
        Or.inr (nzPair171 x h),
        Or.inr (nzPair171 x h),
        Or.inr (nzPair179 x ok h),
        Or.inr (nzPair180 x h),
        Or.inr (nzPair179 x ok h),
        Or.inr (nzPair180 x h),
        Or.inl (nzPair181 x h),
        Or.inr (nzPair182 x ok h),
        Or.inl (nzPair183 x h),
        Or.inr (nzPair180 x h),
        Or.inl (nzPair190 x ok h),
        Or.inl (nzPair194 x ok h)⟩
      grind
theorem G_00010_distinct (x : R) (ok : Good R) (h : (2*x - 3) = 0) :
    (2*x + 1) ≠ 0 := nzPair192 x ok h
theorem count_G_00010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_G_00010 = 1 + 1 := by
  have n0 : Tally.size l (fun x => (2*x - 3)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(-3)=0) ?_) (Tally.linear l nd full 2 (-3) ok.two)
    intro x; grind
  have n1 : Tally.size l (fun x => (2*x + 1)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(1)=0) ?_) (Tally.linear l nd full 2 (1) ok.two)
    intro x; grind
  rw [Tally.same l (fun x => G_00010 x ok)]
  rw [Tally.union l _ _ (fun x => G_00010_distinct x ok), n0, n1]
def check_G_11001 (x : R) : Prop :=
    (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2*x - 1) : R) ≠ 0) ∧
      (((-3*x - 2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-3*x - 2) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((3*x + 2) : R) ≠ 0 ∨ ((-4*x - 3) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((4*x + 1) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((2*x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-x - 2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((-x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x + 2) : R) ≠ 0 ∨ ((-4*x - 5) : R) ≠ 0) ∧
      (((-3*x) : R) ≠ 0 ∨ ((4*x - 1) : R) ≠ 0) ∧
      (((-2*x^2 - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((4*x + 2) : R) ≠ 0 ∨ ((-8*x - 4) : R) ≠ 0) ∧
      (((-4*x^2 - 2*x) : R) ≠ 0 ∨ ((-4*x - 2) : R) ≠ 0)
theorem G_11001 (x : R) (ok : Good R) :
    check_G_11001 x ↔ (2*x - 1) = 0 ∨ (2*x + 3) = 0 := by
  unfold check_G_11001
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42⟩
    have eq0 : (-1) * (16*x^4 + 32*x^3 + 8*x^2 - 8*x - 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (2*x - 1) * (8*x^3 + 20*x^2 + 14*x + 3) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have eq2 : (2*x + 3) * (4*x^2 + 4*x + 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · exact Or.inr hf
    have eq3 : (2*x + 1) * (2*x + 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r20
      grind
    have hf : (2*x + 1) = 0 := by grind
    have bad := r20
    grind
  · rintro (h|h)
    · refine ⟨?_,
        nzPair195 x h,
        Or.inr (nzPair196 x h),
        Or.inr (nzPair196 x h),
        Or.inl (nzPair195 x h),
        Or.inl (nzPair195 x h),
        nzPair196 x h,
        Or.inl (nzPair197 x ok h),
        Or.inr (nzPair198 x ok h),
        Or.inl (nzPair196 x h),
        Or.inl (nzPair196 x h),
        Or.inl (nzPair197 x ok h),
        Or.inr (nzPair195 x h),
        Or.inr (nzPair195 x h),
        Or.inr (nzPair195 x h),
        Or.inl (nzPair199 x h),
        Or.inl (nzPair199 x h),
        Or.inl (nzPair200 x ok h),
        Or.inl (nzPair201 x h),
        Or.inr (nzPair195 x h),
        Or.inl (nzPair202 x h),
        nzPair203 x ok h,
        Or.inr (nzPair195 x h),
        Or.inl (nzPair199 x h),
        Or.inr (nzPair204 x h),
        Or.inl (nzPair205 x ok h),
        Or.inr (nzPair206 x ok h),
        Or.inr (nzPair204 x h),
        Or.inr (nzPair207 x ok h),
        Or.inl (nzPair208 x h),
        Or.inr (nzPair204 x h),
        Or.inl (nzPair209 x h),
        Or.inr (nzPair210 x ok h),
        Or.inl (nzPair211 x ok h),
        Or.inl (nzPair201 x h),
        Or.inl (nzPair201 x h),
        Or.inl (nzPair212 x ok h),
        Or.inr (nzPair213 x h),
        Or.inl (nzPair214 x ok h),
        Or.inr (nzPair215 x h),
        Or.inr (nzPair213 x h),
        Or.inl (nzPair216 x h),
        Or.inl (nzPair217 x ok h),
        Or.inl (nzPair218 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair219 x h,
        Or.inr (nzPair220 x h),
        Or.inr (nzPair220 x h),
        Or.inl (nzPair219 x h),
        Or.inl (nzPair219 x h),
        nzPair220 x h,
        Or.inl (nzPair221 x ok h),
        Or.inr (nzPair222 x ok h),
        Or.inl (nzPair220 x h),
        Or.inl (nzPair220 x h),
        Or.inl (nzPair221 x ok h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair222 x ok h),
        Or.inl (nzPair223 x ok h),
        Or.inl (nzPair224 x h),
        Or.inr (nzPair222 x ok h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair225 x ok h),
        nzPair226 x ok h,
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inl (nzPair227 x h),
        Or.inr (nzPair228 x h),
        Or.inr (nzPair228 x h),
        Or.inl (nzPair223 x ok h),
        Or.inr (nzPair229 x ok h),
        Or.inl (nzPair230 x ok h),
        Or.inr (nzPair231 x ok h),
        Or.inr (nzPair228 x h),
        Or.inl (nzPair232 x h),
        Or.inr (nzPair233 x ok h),
        Or.inl (nzPair234 x ok h),
        Or.inr (nzPair235 x h),
        Or.inl (nzPair232 x h),
        Or.inr (nzPair236 x ok h),
        Or.inl (nzPair237 x h),
        Or.inl (nzPair238 x ok h),
        Or.inr (nzPair236 x ok h),
        Or.inr (nzPair235 x h),
        Or.inl (nzPair239 x ok h),
        Or.inr (nzPair240 x ok h)⟩
      grind
theorem G_11001_distinct (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    (2*x + 3) ≠ 0 := nzPair241 x ok h
theorem count_G_11001 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_G_11001 = 1 + 1 := by
  have n0 : Tally.size l (fun x => (2*x - 1)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(-1)=0) ?_) (Tally.linear l nd full 2 (-1) ok.two)
    intro x; grind
  have n1 : Tally.size l (fun x => (2*x + 3)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(3)=0) ?_) (Tally.linear l nd full 2 (3) ok.two)
    intro x; grind
  rw [Tally.same l (fun x => G_11001 x ok)]
  rw [Tally.union l _ _ (fun x => G_11001_distinct x ok), n0, n1]
def check_G_11010 (x : R) : Prop :=
    (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2*x - 1) : R) ≠ 0) ∧
      (((-x - 2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((-x - 2) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((3*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x + 2) : R) ≠ 0 ∨ ((-4*x - 5) : R) ≠ 0) ∧
      (((-3*x) : R) ≠ 0 ∨ ((4*x - 1) : R) ≠ 0) ∧
      (((-2*x^2 - 1) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((2*x^2 + 2*x - 1) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((-3*x - 2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((-x - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((-3*x - 2) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((3*x + 2) : R) ≠ 0 ∨ ((-4*x - 3) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((4*x + 1) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x - 1) : R) ≠ 0 ∨ ((-2*x) : R) ≠ 0) ∧
      (((2*x^2 - 1) : R) ≠ 0 ∨ ((2*x + 2) : R) ≠ 0) ∧
      (((4*x + 2) : R) ≠ 0 ∨ ((-8*x - 4) : R) ≠ 0) ∧
      (((4*x^2 + 2*x) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0)
theorem G_11010 (x : R) (ok : Good R) :
    check_G_11010 x ↔ (2*x - 1) = 0 ∨ (2*x + 3) = 0 := by
  unfold check_G_11010
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42⟩
    have eq0 : (-1) * (16*x^4 + 32*x^3 + 8*x^2 - 8*x - 3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((Ne.symm (Field.zero_ne_one (α := R))) (by grind))
    have eq1 : (2*x - 1) * (8*x^3 + 20*x^2 + 14*x + 3) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · exact Or.inl hf
    have eq2 : (2*x + 3) * (4*x^2 + 4*x + 1) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · exact Or.inr hf
    have eq3 : (2*x + 1) * (2*x + 1) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r20
      grind
    have hf : (2*x + 1) = 0 := by grind
    have bad := r20
    grind
  · rintro (h|h)
    · refine ⟨?_,
        nzPair195 x h,
        Or.inr (nzPair196 x h),
        Or.inr (nzPair196 x h),
        Or.inl (nzPair195 x h),
        Or.inl (nzPair195 x h),
        nzPair196 x h,
        Or.inl (nzPair197 x ok h),
        Or.inr (nzPair198 x ok h),
        Or.inl (nzPair196 x h),
        Or.inl (nzPair196 x h),
        Or.inl (nzPair197 x ok h),
        Or.inr (nzPair195 x h),
        Or.inr (nzPair195 x h),
        Or.inr (nzPair195 x h),
        Or.inl (nzPair199 x h),
        Or.inl (nzPair199 x h),
        Or.inl (nzPair200 x ok h),
        Or.inl (nzPair201 x h),
        Or.inr (nzPair195 x h),
        Or.inl (nzPair202 x h),
        nzPair203 x ok h,
        Or.inr (nzPair210 x ok h),
        Or.inl (nzPair211 x ok h),
        Or.inl (nzPair201 x h),
        Or.inl (nzPair201 x h),
        Or.inl (nzPair212 x ok h),
        Or.inr (nzPair213 x h),
        Or.inl (nzPair214 x ok h),
        Or.inr (nzPair215 x h),
        Or.inr (nzPair213 x h),
        Or.inl (nzPair216 x h),
        Or.inr (nzPair195 x h),
        Or.inl (nzPair199 x h),
        Or.inr (nzPair204 x h),
        Or.inl (nzPair205 x ok h),
        Or.inr (nzPair206 x ok h),
        Or.inr (nzPair204 x h),
        Or.inr (nzPair207 x ok h),
        Or.inl (nzPair208 x h),
        Or.inr (nzPair204 x h),
        Or.inl (nzPair209 x h),
        Or.inl (nzPair217 x ok h),
        Or.inl (nzPair242 x ok h)⟩
      grind
    · refine ⟨?_,
        nzPair219 x h,
        Or.inr (nzPair220 x h),
        Or.inr (nzPair220 x h),
        Or.inl (nzPair219 x h),
        Or.inl (nzPair219 x h),
        nzPair220 x h,
        Or.inl (nzPair221 x ok h),
        Or.inr (nzPair222 x ok h),
        Or.inl (nzPair220 x h),
        Or.inl (nzPair220 x h),
        Or.inl (nzPair221 x ok h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair222 x ok h),
        Or.inl (nzPair223 x ok h),
        Or.inl (nzPair224 x h),
        Or.inr (nzPair222 x ok h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair225 x ok h),
        nzPair226 x ok h,
        Or.inl (nzPair232 x h),
        Or.inr (nzPair233 x ok h),
        Or.inl (nzPair234 x ok h),
        Or.inr (nzPair235 x h),
        Or.inl (nzPair232 x h),
        Or.inr (nzPair236 x ok h),
        Or.inl (nzPair237 x h),
        Or.inl (nzPair238 x ok h),
        Or.inr (nzPair236 x ok h),
        Or.inr (nzPair235 x h),
        Or.inr (nzPair219 x h),
        Or.inr (nzPair219 x h),
        Or.inl (nzPair227 x h),
        Or.inr (nzPair228 x h),
        Or.inr (nzPair228 x h),
        Or.inl (nzPair223 x ok h),
        Or.inr (nzPair229 x ok h),
        Or.inl (nzPair230 x ok h),
        Or.inr (nzPair231 x ok h),
        Or.inr (nzPair228 x h),
        Or.inl (nzPair239 x ok h),
        Or.inr (nzPair239 x ok h)⟩
      grind
theorem G_11010_distinct (x : R) (ok : Good R) (h : (2*x - 1) = 0) :
    (2*x + 3) ≠ 0 := nzPair241 x ok h
theorem count_G_11010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_G_11010 = 1 + 1 := by
  have n0 : Tally.size l (fun x => (2*x - 1)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(-1)=0) ?_) (Tally.linear l nd full 2 (-1) ok.two)
    intro x; grind
  have n1 : Tally.size l (fun x => (2*x + 3)=0) = 1 := by
    refine Eq.trans (Tally.same l (Q := fun x => 2*x+(3)=0) ?_) (Tally.linear l nd full 2 (3) ok.two)
    intro x; grind
  rw [Tally.same l (fun x => G_11010 x ok)]
  rw [Tally.union l _ _ (fun x => G_11010_distinct x ok), n0, n1]
def check_I_00010 (x : R) : Prop :=
    (4*x^5 - 8*x^4 + 8*x^3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧
      (((2 - x) : R) ≠ 0) ∧
      (((x^2 - x + 2) : R) ≠ 0 ∨ ((x - 2) : R) ≠ 0) ∧
      (((x^2 + x - 2) : R) ≠ 0 ∨ ((x - 2) : R) ≠ 0) ∧
      (((x^2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x^2) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((2*x^2 - 2*x) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧
      (((-x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((4 - x^2) : R) ≠ 0) ∧
      (((-x^3 + x^2 - 2*x) : R) ≠ 0 ∨ ((-x^2 + 4*x - 4) : R) ≠ 0) ∧
      (((2*x^3 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((2*x^2 - 6*x + 4) : R) ≠ 0) ∧
      (((3*x^2 - 2*x) : R) ≠ 0 ∨ ((2*x - 4) : R) ≠ 0) ∧
      (((x^2 - x) : R) ≠ 0) ∧
      (((-2*x^2 + 2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((-x^2 + x + 2) : R) ≠ 0) ∧
      (((x^3 - 2*x^2 + x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧
      (((-x^3 + x) : R) ≠ 0 ∨ ((-x^2 + x + 2) : R) ≠ 0) ∧
      (((2*x^3 - 2*x^2) : R) ≠ 0 ∨ ((2*x^2 - 4*x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2*x^2) : R) ≠ 0) ∧
      (((-x^4 + x^3) : R) ≠ 0 ∨ ((-x^3 + 3*x^2) : R) ≠ 0) ∧
      (((x^4 - 3*x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^3 - 3*x^2 + 4*x) : R) ≠ 0) ∧
      (((x^4 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((x^3 - 3*x^2 + 4) : R) ≠ 0) ∧
      (((-x^4 + 2*x^3 - 3*x^2 + 2*x) : R) ≠ 0 ∨ ((-x^3 + 3*x^2 - 4*x + 4) : R) ≠ 0)
theorem I_00010 (x : R) (ok : Good R) :
    check_I_00010 x ↔ (x^2 - 2*x + 2) = 0 := by
  unfold check_I_00010
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42⟩
    have eq0 : (4) * (x^5 - 2*x^4 + 2*x^3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((nz4 ok) (by grind))
    have eq1 : (x) * (x^4 - 2*x^3 + 2*x^2) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r4
      grind
    have eq2 : (x) * (x^3 - 2*x^2 + 2*x) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r4
      grind
    have eq3 : (x) * (x^2 - 2*x + 2) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r4
      grind
    have hf : (x^2 - 2*x + 2) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair243 x h,
      Or.inr (nzPair243 x h),
      Or.inr (nzPair243 x h),
      Or.inr (nzPair244 x ok h),
      Or.inl (nzPair245 x ok h),
      nzPair246 x ok h,
      Or.inr (nzPair244 x ok h),
      Or.inr (nzPair244 x ok h),
      Or.inl (nzPair245 x ok h),
      Or.inl (nzPair245 x ok h),
      Or.inr (nzPair247 x ok h),
      Or.inr (nzPair248 x ok h),
      nzPair245 x ok h,
      Or.inl (nzPair249 x ok h),
      Or.inr (nzPair247 x ok h),
      Or.inr (nzPair244 x ok h),
      Or.inr (nzPair250 x ok h),
      Or.inr (nzPair250 x ok h),
      Or.inr (nzPair251 x ok h),
      Or.inl (nzPair252 x ok h),
      nzPair247 x ok h,
      Or.inr (nzPair253 x ok h),
      Or.inr (nzPair253 x ok h),
      Or.inl (nzPair251 x ok h),
      Or.inl (nzPair251 x ok h),
      Or.inl (nzPair254 x ok h),
      Or.inr (nzPair255 x ok h),
      Or.inr (nzPair256 x ok h),
      Or.inr (nzPair257 x ok h),
      Or.inl (nzPair258 x ok h),
      Or.inr (nzPair255 x ok h),
      nzPair259 x ok h,
      Or.inr (nzPair244 x ok h),
      Or.inl (nzPair260 x ok h),
      Or.inl (nzPair260 x ok h),
      Or.inl (nzPair261 x ok h),
      Or.inr (nzPair262 x ok h),
      Or.inr (nzPair263 x ok h),
      Or.inr (nzPair264 x ok h),
      Or.inl (nzPair265 x ok h),
      Or.inr (nzPair266 x ok h),
      Or.inr (nzPair267 x ok h),
      Or.inr (nzPair268 x ok h)⟩
    grind
theorem count_I_00010 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_I_00010 = (1+Roots.chi (-1:R)) := by
  have n0 : Tally.size l (fun x => (x^2 - 2*x + 2)=0) = (1+Roots.chi (-1:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(-2)*x+(2)=0) ?_) (Tally.mono l nd full ok.two (-2) (2) 2 (-1) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => I_00010 x ok)]
  exact n0
def check_I_00100 (x : R) : Prop :=
    (-4*x^5 - 8*x^4 - 8*x^3) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - x - 2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 + x + 2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-2*x - 4) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x - 4) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - 4) : R) ≠ 0) ∧
      (((x^3 + x^2 + 2*x) : R) ≠ 0 ∨ ((x^2 + 4*x + 4) : R) ≠ 0) ∧
      (((3*x^2 + 2*x) : R) ≠ 0 ∨ ((2*x + 4) : R) ≠ 0) ∧
      (((-2*x^3 - 3*x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x^2 - 6*x - 4) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x^2 - 2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((x^2 + x - 2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0) ∧
      (((x^3 - x) : R) ≠ 0 ∨ ((x^2 + x - 2) : R) ≠ 0) ∧
      (((-x^3 - 2*x^2 - x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0) ∧
      (((2*x^3 + 2*x^2) : R) ≠ 0 ∨ ((2*x^2 + 4*x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2*x^2) : R) ≠ 0) ∧
      (((-x^4 - 3*x^3 - 2*x^2) : R) ≠ 0 ∨ ((-x^3 - 3*x^2 - 4*x) : R) ≠ 0) ∧
      (((x^4 + x^3) : R) ≠ 0 ∨ ((x^3 + 3*x^2) : R) ≠ 0) ∧
      (((-x^4 + 3*x^2 + 2*x) : R) ≠ 0 ∨ ((-x^3 - 3*x^2 + 4) : R) ≠ 0) ∧
      (((x^4 + 2*x^3 + 3*x^2 + 2*x) : R) ≠ 0 ∨ ((x^3 + 3*x^2 + 4*x + 4) : R) ≠ 0)
theorem I_00100 (x : R) (ok : Good R) :
    check_I_00100 x ↔ (x^2 + 2*x + 2) = 0 := by
  unfold check_I_00100
  constructor
  · rintro ⟨he,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44⟩
    have eq0 : (-4) * (x^5 + 2*x^4 + 2*x^3) = 0 := by grind
    rcases zero eq0 with hf | rem0
    · exact False.elim ((nz4 ok) (by grind))
    have eq1 : (x) * (x^4 + 2*x^3 + 2*x^2) = 0 := by grind
    rcases zero eq1 with hf | rem1
    · have bad := r4
      grind
    have eq2 : (x) * (x^3 + 2*x^2 + 2*x) = 0 := by grind
    rcases zero eq2 with hf | rem2
    · have bad := r4
      grind
    have eq3 : (x) * (x^2 + 2*x + 2) = 0 := by grind
    rcases zero eq3 with hf | rem3
    · have bad := r4
      grind
    have hf : (x^2 + 2*x + 2) = 0 := by grind
    exact hf
  · intro h
    refine ⟨?_,
      nzPair269 x h,
      Or.inr (nzPair269 x h),
      Or.inr (nzPair269 x h),
      Or.inr (nzPair270 x ok h),
      Or.inl (nzPair271 x ok h),
      nzPair272 x ok h,
      Or.inr (nzPair270 x ok h),
      Or.inr (nzPair270 x ok h),
      Or.inl (nzPair271 x ok h),
      Or.inl (nzPair271 x ok h),
      Or.inr (nzPair273 x ok h),
      Or.inl (nzPair274 x ok h),
      nzPair271 x ok h,
      Or.inl (nzPair275 x ok h),
      Or.inl (nzPair276 x ok h),
      Or.inr (nzPair277 x ok h),
      Or.inl (nzPair278 x ok h),
      Or.inr (nzPair277 x ok h),
      Or.inr (nzPair279 x ok h),
      Or.inl (nzPair280 x ok h),
      Or.inr (nzPair281 x ok h),
      nzPair282 x ok h,
      Or.inl (nzPair283 x ok h),
      Or.inr (nzPair282 x ok h),
      Or.inl (nzPair275 x ok h),
      Or.inl (nzPair275 x ok h),
      Or.inl (nzPair284 x ok h),
      Or.inl (nzPair285 x ok h),
      Or.inr (nzPair286 x ok h),
      Or.inr (nzPair287 x ok h),
      Or.inr (nzPair288 x ok h),
      Or.inl (nzPair289 x ok h),
      nzPair274 x ok h,
      Or.inr (nzPair277 x ok h),
      Or.inr (nzPair277 x ok h),
      Or.inl (nzPair278 x ok h),
      Or.inr (nzPair283 x ok h),
      Or.inr (nzPair290 x ok h),
      Or.inr (nzPair283 x ok h),
      Or.inl (nzPair291 x ok h),
      Or.inr (nzPair292 x ok h),
      Or.inr (nzPair293 x ok h),
      Or.inl (nzPair294 x ok h),
      Or.inr (nzPair295 x ok h),
      Or.inr (nzPair296 x ok h)⟩
    grind
theorem count_I_00100 (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    Tally.size l check_I_00100 = (1+Roots.chi (-1:R)) := by
  have n0 : Tally.size l (fun x => (x^2 + 2*x + 2)=0) = (1+Roots.chi (-1:R)) := by
    refine Eq.trans (Tally.same l (Q := fun x => x*x+(2)*x+(2)=0) ?_) (Tally.mono l nd full ok.two (2) (2) 2 (-1) ok.two (by grind))
    intro x; grind
  rw [Tally.same l (fun x => I_00100 x ok)]
  exact n0
def check_A_01 (R : Type) [Field R] : Prop :=
      ((3) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0)
theorem count_A_01 (ok : Good R) :
    (if check_A_01 R then (1:Int) else 0) = 0 := by
  have h : ¬check_A_01 R := by
    intro bad
    have he := bad.1
    exact ok.three (by grind)
  simp [h]
def check_A_10 (R : Type) [Field R] : Prop :=
      ((3) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0)
theorem count_A_10 (ok : Good R) :
    (if check_A_10 R then (1:Int) else 0) = 0 := by
  have h : ¬check_A_10 R := by
    intro bad
    have he := bad.1
    exact ok.three (by grind)
  simp [h]
def check_C_0010 (R : Type) [Field R] : Prop :=
      ((5) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0)
theorem count_C_0010 (ok : Good R) :
    (if check_C_0010 R then (1:Int) else 0) = 0 := by
  have h : ¬check_C_0010 R := by
    intro bad
    have he := bad.1
    exact ok.five (by grind)
  simp [h]
def check_C_1100 (R : Type) [Field R] : Prop :=
      ((5) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧
      (((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-6) : R) ≠ 0)
theorem count_C_1100 (ok : Good R) :
    (if check_C_1100 R then (1:Int) else 0) = 0 := by
  have h : ¬check_C_1100 R := by
    intro bad
    have he := bad.1
    exact ok.five (by grind)
  simp [h]
def check_E_0000 (R : Type) [Field R] : Prop :=
      ((15) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0)
theorem count_E_0000 (ok : Good R) :
    (if check_E_0000 R then (1:Int) else 0) = 0 := by
  have h : ¬check_E_0000 R := by
    intro bad
    have he := bad.1
    exact (nz15 ok) (by grind)
  simp [h]
def check_E_1011 (R : Type) [Field R] : Prop :=
      ((15) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0)
theorem count_E_1011 (ok : Good R) :
    (if check_E_1011 R then (1:Int) else 0) = 0 := by
  have h : ¬check_E_1011 R := by
    intro bad
    have he := bad.1
    exact (nz15 ok) (by grind)
  simp [h]
def check_H_00101 (R : Type) [Field R] : Prop :=
      ((-9) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((12) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((8) : R) ≠ 0 ∨ ((12) : R) ≠ 0)
theorem count_H_00101 (ok : Good R) :
    (if check_H_00101 R then (1:Int) else 0) = 0 := by
  have h : ¬check_H_00101 R := by
    intro bad
    have he := bad.1
    exact (nz9 ok) (by grind)
  simp [h]
def check_H_11100 (R : Type) [Field R] : Prop :=
      ((-9) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((8) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((-6) : R) ≠ 0)
theorem count_H_11100 (ok : Good R) :
    (if check_H_11100 R then (1:Int) else 0) = 0 := by
  have h : ¬check_H_11100 R := by
    intro bad
    have he := bad.1
    exact (nz9 ok) (by grind)
  simp [h]
def check_J_00000 (x : R) : Prop :=
      ((-x^4 + 2*x^3 - x^2 + 4) : R) = 0 ∧
      ((4*x^2 - 4*x + 4) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧
      (((x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((x^2 - x + 2) : R) ≠ 0) ∧
      (((x^3 - 3*x^2) : R) ≠ 0 ∨ ((x^2 - 5*x + 2) : R) ≠ 0)
theorem count_J_00000 (l : List R) (ok : Good R) :
    Tally.size l check_J_00000 = 0 := by
  have h (x : R) : ¬check_J_00000 x := fun hx => reject_J_00000 x ok hx.1 hx.2.1
  simp [Tally.size, h]
def check_J_00001 (x : R) : Prop :=
      ((-x^4 + 2*x^3 - x^2 + 4) : R) = 0 ∧
      ((-4*x^2 + 4*x + 4) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-x^2 + 2*x + 1) : R) ≠ 0 ∨ ((3 - x) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x + 1) : R) ≠ 0) ∧
      (((-2*x^2) : R) ≠ 0 ∨ ((2 - 4*x) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((x^3 + x^2) : R) ≠ 0 ∨ ((x^2 + 3*x - 2) : R) ≠ 0) ∧
      (((x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((x^2 - x - 2) : R) ≠ 0)
theorem count_J_00001 (l : List R) (ok : Good R) :
    Tally.size l check_J_00001 = 0 := by
  have h (x : R) : ¬check_J_00001 x := fun hx => reject_J_00001 x ok hx.1 hx.2.1
  simp [Tally.size, h]
def check_J_10010 (x : R) : Prop :=
      ((-x^4 - 2*x^3 - x^2 + 4) : R) = 0 ∧
      ((-4*x^2 - 4*x + 4) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((-x^2 + 2*x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-2*x^2 + x) : R) ≠ 0 ∨ ((2 - 2*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((x^3 - 2*x^2) : R) ≠ 0 ∨ ((x^2 - 4*x) : R) ≠ 0) ∧
      (((-x^3 - x^2 + 2*x) : R) ≠ 0 ∨ ((-x^2 - x + 2) : R) ≠ 0) ∧
      (((-x^3 + x^2) : R) ≠ 0 ∨ ((-x^2 + 3*x + 2) : R) ≠ 0)
theorem count_J_10010 (l : List R) (ok : Good R) :
    Tally.size l check_J_10010 = 0 := by
  have h (x : R) : ¬check_J_10010 x := fun hx => reject_J_10010 x ok hx.1 hx.2.1
  simp [Tally.size, h]
def check_J_10011 (x : R) : Prop :=
      ((-x^4 - 2*x^3 - x^2 + 4) : R) = 0 ∧
      ((4*x^2 + 4*x + 4) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((x - 1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((2*x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((-x^2 + x) : R) ≠ 0 ∨ ((2 - x) : R) ≠ 0) ∧
      (((x^2 + x) : R) ≠ 0 ∨ ((x + 2) : R) ≠ 0) ∧
      (((x + 1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((1 - x) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((-2*x) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((x^2 + 1) : R) ≠ 0 ∨ ((x - 1) : R) ≠ 0) ∧
      (((-x^2 - 2*x + 1) : R) ≠ 0 ∨ ((-x - 3) : R) ≠ 0) ∧
      (((2*x^2) : R) ≠ 0 ∨ ((4*x + 2) : R) ≠ 0) ∧
      (((x) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-x - 2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((-x^2) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((-x^2 - 2*x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-x) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2*x^2 - x) : R) ≠ 0 ∨ ((-2*x - 2) : R) ≠ 0) ∧
      (((x^3 + 2*x^2) : R) ≠ 0 ∨ ((x^2 + 4*x) : R) ≠ 0) ∧
      (((x^3) : R) ≠ 0 ∨ ((x^2) : R) ≠ 0) ∧
      (((-x^3 - 3*x^2) : R) ≠ 0 ∨ ((-x^2 - 5*x - 2) : R) ≠ 0) ∧
      (((-x^3 - x^2 - 2*x) : R) ≠ 0 ∨ ((-x^2 - x - 2) : R) ≠ 0)
theorem count_J_10011 (l : List R) (ok : Good R) :
    Tally.size l check_J_10011 = 0 := by
  have h (x : R) : ¬check_J_10011 x := fun hx => reject_J_10011 x ok hx.1 hx.2.1
  simp [Tally.size, h]
def check_K_00100 (R : Type) [Field R] : Prop :=
      ((7) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((9) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((-7) : R) ≠ 0 ∨ ((-12) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((-7) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((8) : R) ≠ 0) ∧
      (((-10) : R) ≠ 0 ∨ ((-18) : R) ≠ 0) ∧
      (((-8) : R) ≠ 0 ∨ ((-12) : R) ≠ 0)
theorem count_K_00100 (ok : Good R) :
    (if check_K_00100 R then (1:Int) else 0) = (if (7:R)=0 then 1 else 0) := by
  have h : check_K_00100 R ↔ (7:R)=0 := by
    constructor
    · exact fun h => h.1
    intro h
    exact ⟨h,
      (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl ok.two,
      Or.inr (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inr ok.two,
      Or.inl ok.two,
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl ok.two,
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp ok.three),
      Or.inl (opp ok.two),
      Or.inl (opp ok.two),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp ok.three),
      Or.inl ok.three,
      (opp ok.three),
      Or.inl (opp (nz4 ok)),
      Or.inl ok.two,
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp (nz4 ok)),
      Or.inl ok.two,
      Or.inl (opp ok.two),
      Or.inl (nz4 ok),
      Or.inl ok.five,
      Or.inr (opp (nz12 ok)),
      Or.inl (nz4 ok),
      Or.inl ok.two,
      Or.inl ok.three,
      Or.inl ok.three,
      Or.inl (nz4 ok),
      Or.inl ok.two,
      Or.inl (opp (nz4 ok)),
      Or.inl ok.five,
      Or.inl (opp (nz10 ok)),
      Or.inl (opp (nz8 ok))⟩
  simp only [h]
def check_K_11001 (R : Type) [Field R] : Prop :=
      ((7) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧
      (((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((-9) : R) ≠ 0) ∧
      (((-7) : R) ≠ 0 ∨ ((12) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-6) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((6) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((-7) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((8) : R) ≠ 0) ∧
      (((-10) : R) ≠ 0 ∨ ((18) : R) ≠ 0) ∧
      (((-8) : R) ≠ 0 ∨ ((12) : R) ≠ 0)
theorem count_K_11001 (ok : Good R) :
    (if check_K_11001 R then (1:Int) else 0) = (if (7:R)=0 then 1 else 0) := by
  have h : check_K_11001 R ↔ (7:R)=0 := by
    constructor
    · exact fun h => h.1
    intro h
    exact ⟨h,
      (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl ok.two,
      Or.inr (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp ok.two),
      Or.inr ok.two,
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp ok.two),
      Or.inr (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl (opp ok.three),
      Or.inl (opp ok.two),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp ok.three),
      Or.inl (Ne.symm (Field.zero_ne_one (α := R))),
      Or.inl ok.three,
      ok.three,
      Or.inl ok.two,
      Or.inl (opp (nz4 ok)),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl (opp (Ne.symm (Field.zero_ne_one (α := R)))),
      Or.inl ok.two,
      Or.inl (opp (nz4 ok)),
      Or.inl (nz4 ok),
      Or.inr (nz12 ok),
      Or.inl ok.five,
      Or.inl (opp ok.two),
      Or.inl (opp (nz4 ok)),
      Or.inl (opp ok.three),
      Or.inl ok.two,
      Or.inl (nz4 ok),
      Or.inl (opp ok.five),
      Or.inl (opp (nz10 ok)),
      Or.inl (opp (nz8 ok))⟩
  simp only [h]
def check_L_00001 (R : Type) [Field R] : Prop :=
      ((24) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((5) : R) ≠ 0)
theorem count_L_00001 (ok : Good R) :
    (if check_L_00001 R then (1:Int) else 0) = 0 := by
  have h : ¬check_L_00001 R := by
    intro bad
    have he := bad.1
    exact (nz24 ok) (by grind)
  simp [h]
def check_L_10110 (R : Type) [Field R] : Prop :=
      ((24) : R) = 0 ∧
      (((1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((2) : R) ≠ 0 ∨ ((0) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((-1) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((1) : R) ≠ 0) ∧
      (((-4) : R) ≠ 0 ∨ ((3) : R) ≠ 0) ∧
      (((5) : R) ≠ 0 ∨ ((-3) : R) ≠ 0) ∧
      (((4) : R) ≠ 0 ∨ ((-4) : R) ≠ 0) ∧
      (((-2) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((-1) : R) ≠ 0 ∨ ((2) : R) ≠ 0) ∧
      (((-3) : R) ≠ 0 ∨ ((4) : R) ≠ 0) ∧
      (((0) : R) ≠ 0 ∨ ((-2) : R) ≠ 0) ∧
      (((3) : R) ≠ 0 ∨ ((-5) : R) ≠ 0) ∧
      (((-5) : R) ≠ 0 ∨ ((5) : R) ≠ 0) ∧
      (((1) : R) ≠ 0 ∨ ((1) : R) ≠ 0)
theorem count_L_10110 (ok : Good R) :
    (if check_L_10110 R then (1:Int) else 0) = 0 := by
  have h : ¬check_L_10110 R := by
    intro bad
    have he := bad.1
    exact (nz24 ok) (by grind)
  simp [h]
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
theorem evaluate (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (ok : Good R) :
    evaluated l = ⟨0, 4+2*Roots.chi (-1:R)+2*Roots.chi (2:R), 0, 2+2*Roots.chi (-7:R), 0,
    4+2*Roots.chi (5:R)+2*Roots.chi (-3:R), 8, 0, 2+2*Roots.chi (-1:R), 0,
    2*(if (7:R)=0 then 1 else 0), 0⟩ := by
  unfold evaluated
  rw [count_A_01 ok,
      count_A_10 ok,
      count_B_0000 l nd full ok,
      count_B_1000 l nd full ok,
      count_C_0010 ok,
      count_C_1100 ok,
      count_D_0000 l nd full ok,
      count_D_1001 l nd full ok,
      count_E_0000 ok,
      count_E_1011 ok,
      count_F_00000 l nd full ok,
      count_F_00001 l nd full ok,
      count_F_10110 l nd full ok,
      count_F_10111 l nd full ok,
      count_G_00001 l nd full ok,
      count_G_00010 l nd full ok,
      count_G_11001 l nd full ok,
      count_G_11010 l nd full ok,
      count_H_00101 ok,
      count_H_11100 ok,
      count_I_00010 l nd full ok,
      count_I_00100 l nd full ok,
      count_J_00000 l ok,
      count_J_00001 l ok,
      count_J_10010 l ok,
      count_J_10011 l ok,
      count_K_00100 ok,
      count_K_11001 ok,
      count_L_00001 ok,
      count_L_10110 ok]
  simp only [Rows.Cores.mk.injEq]
  grind
end Exclusions
end
