module
public import WordCounts
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
section
-- FiniteAvg
namespace FiniteAvg
variable {X : Type}
noncomputable def avg (J : List X) (f : X → ℝ) := (J.map f).sum/(J.length:ℝ)
theorem add (J : List X) (f g : X → ℝ) :
    avg J (fun x => f x+g x)=avg J f+avg J g := by
  have h : (J.map (fun x => f x+g x)).sum=(J.map f).sum+(J.map g).sum := by
    induction J with
    | nil => simp
    | cons i J ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  unfold avg
  rw [h,add_div]
theorem scale (J : List X) (a : ℝ) (f : X → ℝ) :
    avg J (fun x => a*f x)=a*avg J f := by
  have h : (J.map (fun x => a*f x)).sum=a*(J.map f).sum := by
    induction J with
    | nil => simp
    | cons i J ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  unfold avg
  rw [h,mul_div_assoc]
theorem sub (J : List X) (f g : X → ℝ) :
    avg J (fun x => f x-g x)=avg J f-avg J g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (add J f (fun x => -1*g x)).trans
    (congrArg (avg J f + ·) (scale J (-1) g))
theorem constant (J : List X) (h : 0<J.length) (a : ℝ) : avg J (fun _ => a)=a := by
  have t : (J.map (fun _ => a)).sum=(J.length:ℝ)*a := by
    clear h
    induction J with
    | nil => simp
    | cons i J ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  have z : 0 < (J.length:ℝ) := by exact_mod_cast h
  rw [avg,t]
  field_simp
theorem mono (J : List X) (f g : X → ℝ) (h : ∀ x∈J, f x≤g x) : avg J f≤avg J g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction J with
  | nil => simp
  | cons i J ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h i (by simp)) (ih (fun j m => h j (List.mem_cons_of_mem i m)))
theorem congr (J : List X) (f g : X → ℝ) (h : ∀ x∈J, f x=g x) : avg J f=avg J g := by
  rw [avg,List.map_congr_left h]
  rfl
noncomputable def variance (J : List X) (f : X → ℝ) := avg J (fun x => (f x-avg J f)^2)
theorem center (J : List X) (h : 0<J.length) (f : X → ℝ) (c : ℝ) :
    variance J f ≤ avg J (fun x => (f x-c)^2) := by
  have e (x : X) : (f x-c)^2 = (f x-avg J f)^2+
      2*(avg J f-c)*(f x-avg J f)+(avg J f-c)^2 := by ring
  simp only [e,add,scale,sub,constant J h,variance]
  linarith [sq_nonneg (avg J f-c)]
end FiniteAvg
end
section
-- TaylorAvg
open FiniteAvg
namespace TaylorAvg
noncomputable def curve (p x : ℝ) := Real.exp (-x/p)
theorem slope (p x : ℝ) : HasDerivAt (curve p) (-curve p x/p) x := by
  have e := (((hasDerivAt_id' x).neg).div_const p).exp
  simp only [Pi.neg_apply] at e
  unfold curve
  convert e using 1
  ring
theorem curvature (p x : ℝ) (hp : 0<p) (hx : 0≤x) :
    deriv (deriv (curve p)) x=curve p x/p^2 ∧ deriv (deriv (curve p)) x≤1/p^2 := by
  have h : deriv (curve p)=(fun y => -curve p y/p) := funext (fun y => (slope p y).deriv)
  have a : deriv (deriv (curve p)) x=curve p x/p^2 := by
    have e := ((slope p x).neg.div_const p).deriv
    simp only [Pi.neg_apply] at e
    rw [h,e]
    ring
  refine ⟨a,?_⟩
  rw [a]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le))
    (by positivity)
theorem tangent (p x y : ℝ) :
    0≤curve p x-curve p y-(-curve p y/p)*(x-y) := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((y-x)/p)) (Real.exp_pos (-y/p)).le
  rw [←Real.exp_add,show -y/p+(y-x)/p= -x/p by ring] at a
  unfold curve
  exact (sub_nonneg.mpr a).trans_eq (by ring)
theorem upper (p x y : ℝ) (hp : 0<p) (hx : 0≤x) (hy : 0≤y) :
    curve p x-curve p y-(-curve p y/p)*(x-y) ≤ (1/p^2)*(x-y)^2 := by
  have e := tangent p y x
  have a (u : ℝ) (hu : 0≤u) : curve p u≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  have b : (curve p y-curve p x)*(x-y)≤(x-y)^2/p := by
    rcases le_total y x with g|g
    · have v := tangent p x y
      have k := mul_le_mul_of_nonneg_right (a y hy) (sub_nonneg.mpr g)
      have t : curve p y-curve p x≤(x-y)/p := by
        field_simp at v ⊢
        linarith
      exact (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr g)).trans_eq (by ring)
    · have k := mul_le_mul_of_nonneg_right (a x hx) (sub_nonneg.mpr g)
      have t : curve p x-curve p y≤(y-x)/p := by
        field_simp at e ⊢
        linarith
      rw [show (curve p y-curve p x)*(x-y)=(curve p x-curve p y)*(y-x) by ring]
      exact (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr g)).trans_eq (by ring)
  have k := div_le_div_of_nonneg_right b hp.le
  simp only [div_eq_mul_inv,←inv_pow] at k e ⊢
  linarith
theorem average {X : Type} (J : List X) (hj : 0<J.length) (f : X → ℝ)
    (hf : ∀ i∈J,0≤f i) (p : ℝ) (hp : 0<p) :
    |avg J (fun i => curve p (f i))-curve p (avg J f)|≤variance J f/p^2 := by
  let m := avg J f
  have hm : 0≤m := by
    have a := mono J (fun _ => 0) f hf
    rw [constant _ hj] at a
    exact a
  let D := fun i => curve p (f i)-curve p m-(-curve p m/p)*(f i-m)
  have e : avg J D=avg J (fun i => curve p (f i))-curve p (avg J f) := by
    unfold D m
    rw [sub,sub,constant _ hj,scale,sub,constant _ hj]
    ring
  have a := mono J (fun _ => 0) D (fun i _ => tangent p (f i) m)
  have b := mono J D (fun i => (1/p^2)*(f i-m)^2) (fun i hi => upper p _ m hp (hf i hi) hm)
  rw [constant _ hj] at a
  rw [←e,abs_of_nonneg a]
  rw [scale,one_div,inv_mul_eq_div] at b
  exact b
end TaylorAvg
end
section
-- MeanValue
open BitMass BitCost BitAverage BitSpread Strata Sieve FiniteAvg TaylorAvg
open scoped Classical
namespace MeanValue
noncomputable def α (n : ℕ) := (n:ℝ)*(n-3)
noncomputable def a (n : ℕ) := (n:ℝ)/(b n:ℝ)*(2*(convolution n:ℝ)-(b (n-3):ℝ))
noncomputable def L (n : ℕ) (w : W) := (cost n w:ℝ)
noncomputable def Z (n : ℕ) (w : W) := (Z3 w n:ℝ)/3
theorem positive (n : ℕ) (hn : 7≤n) :
    0<(solutions 2 n).length ∧ 0<(b n:ℝ) := by
  have e := (BitError.positive n (by omega)).1
  exact ⟨by unfold b at e;omega,by exact_mod_cast e⟩
theorem cast (n : ℕ) (f : W → ℤ) :
    avg (solutions 2 n) (fun w => (f w:ℝ)) = (total (solutions 2 n) f:ℝ)/(b n:ℝ) := by
  unfold avg b total
  simp [Function.comp_def]
theorem exact_mean (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (L n)=α n-a n := by
  have h := cast n (fun w => (cost n w:ℤ))
  rw [BitCost.original n hn] at h
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at h
  unfold L α a
  rw [h,Nat.cast_sub (by omega)]
  have u := (positive n hn).2
  push_cast
  field_simp
theorem loss_value (n : ℕ) (w : W) :
    (loss n w:ℝ) = 2*(n:ℝ)^2-3*L n w := by
  unfold loss L
  push_cast
  ring
theorem loss_mean (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (fun w => (loss n w:ℝ))≤14*(n:ℝ) := by
  have z := positive n hn
  rw [cast,div_le_iff₀ z.2]
  exact_mod_cast BitMoments.first_moment n hn
theorem mean_error (n : ℕ) (hn : 7≤n) :
    0≤2*(n:ℝ)^2/3-(α n-a n) ∧ 2*(n:ℝ)^2/3-(α n-a n)≤14*(n:ℝ)/3 := by
  have e := loss_mean n hn
  have h := (positive n hn).1
  have g := mono (solutions 2 n) (fun _ => 0) (fun w => (loss n w:ℝ)) (by
    intro w m
    have t := control n w m (by omega)
    exact_mod_cast t.1.trans t.2.1)
  rw [constant _ h] at g
  simp only [loss_value,sub,constant _ h,FiniteAvg.scale,exact_mean n hn] at e g
  constructor <;> linarith
theorem colour (n : ℕ) (w : W) (hn : 7≤n) (h : w ∈ solutions 2 n) :
    let x := (Frequencies.N w n BitColour.red:ℝ)
    let y := (Frequencies.N w n BitColour.blue:ℝ)
    let z := (Frequencies.N w n BitColour.green:ℝ)
    Z n w=(x-n/3)^2+(y-n/3)^2+(z-n/3)^2 ∧
    0≤Z n w ∧ Z n w≤(n:ℝ)^2 ∧
    2*((chosen n w).length:ℝ)=2*(n:ℝ)^2/3-2*n-Z n w := by
  have v := (BitSpread.variance w ((sol_mem _ _ _).mp h).2 n).2
  have t := control n w h (by omega)
  have r : 3*(Z3 w n:ℝ)=(3*(Frequencies.N w n BitColour.red:ℝ)-n)^2+
      (3*(Frequencies.N w n BitColour.blue:ℝ)-n)^2+
      (3*(Frequencies.N w n BitColour.green:ℝ)-n)^2 := by exact_mod_cast v
  have l : 0≤(Z3 w n:ℝ) := by exact_mod_cast t.1
  have u : (Z3 w n:ℝ)≤2*((n:ℝ)*n) := by exact_mod_cast t.2.1.trans t.2.2.1
  have d : 3*(2*((chosen n w).length:ℝ))=2*((n:ℝ)*n)-6*n-(Z3 w n:ℝ) := by
    exact_mod_cast t.2.2.2
  dsimp only [Z]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg (n:ℝ)]
end MeanValue
end
section
-- AverageLaw
open BitMass BitCost BitAverage BitSpread Strata Sieve FiniteAvg TaylorAvg
open scoped Classical
open MeanValue
namespace AverageLaw
theorem centered (n : ℕ) (hn : 7≤n) :
    FiniteAvg.variance (solutions 2 n) (L n)≤28*(n:ℝ)^3/9 := by
  have z := MeanValue.positive n hn
  have u : avg (solutions 2 n) (fun w => ((loss n w^2:ℤ):ℝ))≤28*(n:ℝ)^3 := by
    rw [MeanValue.cast,div_le_iff₀ z.2]
    exact_mod_cast (BitMoments.original n hn).2.2.2.2
  have e (w : W) : ((loss n w^2:ℤ):ℝ)=9*(L n w-2*(n:ℝ)^2/3)^2 := by
    rw [Int.cast_pow,loss_value];ring
  simp only [e,FiniteAvg.scale] at u
  exact (center _ z.1 (L n) (2*(n:ℝ)^2/3)).trans (by linarith)
theorem imbalance (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (Z n) ≤ 14*(n:ℝ)/3 ∧
    avg (solutions 2 n) (fun w => (Z n w)^2) ≤ 28*(n:ℝ)^3/9 := by
  have u := (MeanValue.positive n hn).2
  have t := BitMoments.original n hn
  have c : avg (solutions 2 n) (fun w => (Z3 w n:ℝ)) ≤ 14*(n:ℝ) := by
    rw [MeanValue.cast,div_le_iff₀ u]
    exact_mod_cast t.2.1
  have s : avg (solutions 2 n) (fun w => ((Z3 w n^2:ℤ):ℝ)) ≤ 28*(n:ℝ)^3 := by
    rw [MeanValue.cast,div_le_iff₀ u]
    exact_mod_cast t.2.2.1
  have e (w : W) : (Z3 w n:ℝ)=3*Z n w := by unfold Z;ring
  have g (w : W) : ((Z3 w n^2:ℤ):ℝ)=9*(Z n w)^2 := by rw [Int.cast_pow,e];ring
  simp only [e,FiniteAvg.scale] at c
  simp only [g,FiniteAvg.scale] at s
  constructor <;> linarith
theorem original (n : ℕ) (hn : 7≤n) (p : ℝ) (hp : 0<p) :
    avg (solutions 2 n) (L n)=α n-a n ∧
    |avg (solutions 2 n) (L n)-2*(n:ℝ)^2/3|≤14*(n:ℝ)/3 ∧
    FiniteAvg.variance (solutions 2 n) (L n)≤28*(n:ℝ)^3/9 ∧
    |avg (solutions 2 n) (fun w => Real.exp (-(L n w)/p)) - Real.exp (-(α n-a n)/p)| ≤
      28*(n:ℝ)^3/(9*p^2) := by
  have e := exact_mean n hn
  have u := mean_error n hn
  have t := centered n hn
  refine ⟨e,?_,t,?_⟩
  · rw [e,abs_sub_comm,abs_of_nonneg u.1]
    exact u.2
  · have v := TaylorAvg.average _ (MeanValue.positive n hn).1 (L n)
      (fun _ _ => by unfold L;positivity) p hp
    rw [e] at v
    rw [←div_div]
    exact v.trans (div_le_div_of_nonneg_right t (by positivity))
theorem formulas (n : ℕ) (hn : 7≤n) :
    avg (solutions 2 n) (fun w => (missing n w:ℝ))=(n:ℝ)/(b n:ℝ)*(convolution n:ℝ) ∧
    avg (solutions 2 n) (fun w => (r n (chosen n w):ℝ))=(n:ℝ)*(b (n-3):ℝ)/(b n:ℝ) ∧
    avg (solutions 2 n) (fun w => (Z n w)^2) ≤ (n:ℝ)^2*avg (solutions 2 n) (Z n) ∧
    ∀ w : W, r n (chosen n w)≤n := by
  have e := MeanValue.cast n (fun w => (missing n w:ℤ))
  have v := MeanValue.cast n (fun w => (r n (chosen n w):ℤ))
  rw [BitAverage.average] at e
  rw [correction n hn] at v
  simp only [Int.cast_natCast,Int.cast_mul] at e v
  refine ⟨e.trans (by ring),v,?_,?_⟩
  · rw [←FiniteAvg.scale]
    apply mono
    intro w m
    have h := (colour n w hn m).2
    rw [sq]
    exact mul_le_mul_of_nonneg_right h.2.1 h.1
  · intro w
    simpa [r] using List.length_filter_le (entering n (chosen n w)) (List.range n)
theorem separation (d e i : ℕ) (hd : 1≤d) (he : 1≤e) (hn : 7≤d+e) (hi : i<d+e) :
    let prob := avg (solutions 2 (d+e)) (fun w => (hit (BitGaps.equal d (rot w (i+1))):ℝ))
    prob=2*(b d:ℝ)*(b e:ℝ)/(b (d+e):ℝ) ∧
    |prob-1/3| ≤ 8/3*((2:ℝ)⁻¹^d+(2:ℝ)⁻¹^e) := by
  dsimp only
  rw [MeanValue.cast,BitGaps.original _ _ _ hd he hi]
  push_cast
  refine ⟨rfl,?_⟩
  have a := (MeanValue.positive (d+e) hn).2
  have t : |6*((b d:ℝ)*(b e:ℝ))-(b (d+e):ℝ)|≤2^d+2^e := by
    rw [abs_le]
    exact_mod_cast BitError.point d e hd he
  have u : (2:ℝ)^(d+e) ≤ 8*(b (d+e):ℝ) := by
    exact_mod_cast (BitError.positive (d+e) (by omega)).2
  rw [show 2*(b d:ℝ)*b e/b (d+e)-1/3=
    (6*((b d:ℝ)*b e)-b (d+e))/(3*(b (d+e):ℝ)) by field_simp;ring,abs_div,
      abs_of_pos (show 0<3*(b (d+e):ℝ) by positivity)]
  refine (div_le_div_of_nonneg_right t (by positivity)).trans ?_
  rw [show (8:ℝ)/3*((2:ℝ)⁻¹^d+(2:ℝ)⁻¹^e) =
    (2^d+2^e)/((3:ℝ)*2^(d+e)/8) by rw [pow_add,inv_pow,inv_pow];field_simp;ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
theorem seven : 2*(b 7:ℝ)*a 7 = 406 := by
  have t := BitCost.seven
  have h := (MeanValue.positive 7 (by decide)).2
  unfold a
  rw [t.1,show 7-3=4 by decide,t.2.1]
  push_cast
  field_simp
  ring
end AverageLaw
end
