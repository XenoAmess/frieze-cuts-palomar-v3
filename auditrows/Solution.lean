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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
section
-- ExpBound
namespace ExpBound
theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x^2/2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have h : 1 + x + x^2/2 ≤ Real.exp x := by
      have t := Real.sum_le_exp_of_nonneg hx 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at t
      linarith
    have b : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (1-x)]
    have m := mul_le_mul_of_nonneg_left h b
    have u : 1 ≤ (1 - x + x^2/2) * Real.exp x := by
      refine le_trans ?_ m
      nlinarith [sq_nonneg (x^2)]
    rw [Real.exp_neg, ← one_div]
    linarith [(div_le_iff₀ (Real.exp_pos x)).mpr u]
theorem one_sided (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [←Real.exp_add,show -x+(x-y) = -y by ring] at a
  have b := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr h)
  linarith
theorem lipschitz (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
    linarith [one_sided x y hx h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
    linarith [one_sided y x hy h]
variable {I : Type}
theorem separate (J : List I) (p : I → ℝ) (h : ∀ i ∈ J, 0 ≤ p i ∧ p i ≤ 1) :
    |(J.map (fun i => 1-p i)).prod - Real.exp (-(J.map p).sum)| ≤
      (J.map (fun i => (p i)^2/2)).sum := by
  induction J with
  | nil => simp
  | cons i J ih =>
    have e := h i (by simp)
    have k (j : I) (hj : j ∈ J) := h j (List.mem_cons_of_mem i hj)
    have a := tangent (p i) e.1
    have b : |1-p i-Real.exp (-(p i))| ≤ (p i)^2/2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have u : |1-p i| ≤ 1 := by rw [abs_of_nonneg (by linarith)];linarith
    have s : 0 ≤ (J.map p).sum := List.sum_nonneg (by
      intro t m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      exact (k j hj).1)
    have z : |Real.exp (-(J.map p).sum)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr s)
    simp only [List.map_cons,List.sum_cons,List.prod_cons,neg_add,Real.exp_add]
    let A := (J.map (fun j => 1-p j)).prod
    let B := Real.exp (-(J.map p).sum)
    rw [show (1-p i)*A-Real.exp (-p i)*B =
      (1-p i-Real.exp (-p i))*B+(1-p i)*(A-B) by ring]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) z).trans b)
      ((mul_le_of_le_one_left (abs_nonneg _) u).trans (ih k))
theorem uniform (J : List I) (p : I → ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ i ∈ J, 0 ≤ p i ∧ p i ≤ 1 ∧ q*p i ≤ 32) :
    |(J.map (fun i => 1-p i)).prod - Real.exp (-(J.map p).sum)| ≤
      512*J.length/q^2 := by
  refine le_trans (separate J p (fun i m => ⟨(h i m).1,(h i m).2.1⟩)) ?_
  induction J with
  | nil => simp
  | cons i J ih =>
    have a := h i (by simp)
    have b := mul_self_le_mul_self (mul_nonneg hq.le a.1) a.2.2
    have z : (p i)^2/2 ≤ 512/q^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have w := ih (fun j m => h j (List.mem_cons_of_mem i m))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine le_trans (add_le_add z w) ?_
    exact le_of_eq (by ring)
end ExpBound
end
section
-- RateBridge
namespace RateBridge
variable {I : Type}
noncomputable def rate (T : ℤ) (M : I → ℤ) (i : I) := (M i:ℝ)/(T:ℝ)
theorem add (J : List I) (T : ℤ) (M : I → ℤ) :
    (J.map (rate T M)).sum = ((J.map M).sum : ℝ)/(T:ℝ) := by
  induction J with
  | nil => simp
  | cons i J ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,add_div,ih]
    rfl
theorem mul (J : List I) (T : ℤ) (M : I → ℤ) (ht : 0 < (T:ℝ)) :
    (J.map (fun i => 1-rate T M i)).prod =
      ((J.map (fun i => T-M i)).prod : ℝ)/(T:ℝ)^J.length := by
  induction J with
  | nil => simp
  | cons i J ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,Int.cast_mul,
      Int.cast_sub,ih,List.length_cons,pow_succ]
    unfold rate
    field_simp
theorem individual (p T : ℤ) (M : I → ℤ) (i : I) (ht : 0<T)
    (h : 0≤M i ∧ M i≤T ∧ p*M i≤32*T) :
    0≤rate T M i ∧ rate T M i≤1 ∧ (p:ℝ)*rate T M i≤32 := by
  have a : 0 < (T:ℝ) := by exact_mod_cast ht
  have b : 0 ≤ (M i:ℝ) := by exact_mod_cast h.1
  unfold rate
  refine ⟨div_nonneg b a.le,(div_le_one a).mpr ?_,?_⟩
  · exact_mod_cast h.2.1
  · rw [←mul_div_assoc,div_le_iff₀ a]
    exact_mod_cast h.2.2
theorem from_sum (p T U : ℤ) (s L : ℕ) (hp : 0<p) (ht : 0<T)
    (h : |p*(p*U-L*T)| ≤ 528*(s:ℤ)*T) :
    |(U:ℝ)/T-(L:ℝ)/p| ≤ 528*s/(p:ℝ)^2 := by
  have a : 0 < (T:ℝ) := by exact_mod_cast ht
  have b : 0 < (p:ℝ) := by exact_mod_cast hp
  have z : |(p:ℝ)*(p*U-L*T)| ≤ 528*(s:ℝ)*T := by exact_mod_cast h
  rw [show (U:ℝ)/T-(L:ℝ)/p=(p*(p*U-L*T))/((p:ℝ)^2*T) by field_simp,
      abs_div,abs_of_pos (show 0<(p:ℝ)^2*T by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (z.trans_eq (by field_simp))
theorem from_product (p T N A : ℤ) (j s m : ℕ) (hp : 0<p) (ht : 0<T)
    (h : |p^2*(T*A-T^j*N)| ≤ 722955*(m:ℤ)*s*T^(j+1)) :
    |(N:ℝ)/T-(A:ℝ)/T^j| ≤ 722955*m*s/(p:ℝ)^2 := by
  have a : 0 < (T:ℝ) := by exact_mod_cast ht
  have b : 0 < (p:ℝ) := by exact_mod_cast hp
  have z : |(p:ℝ)^2*(T*A-(T:ℝ)^j*N)| ≤ 722955*(m:ℝ)*s*(T:ℝ)^(j+1) := by exact_mod_cast h
  rw [abs_sub_comm,show (A:ℝ)/T^j-(N:ℝ)/T=
      ((p:ℝ)^2*(T*A-(T:ℝ)^j*N))/((p:ℝ)^2*T^(j+1)) by rw [pow_succ];field_simp;ring,
      abs_div,abs_of_pos (show 0<(p:ℝ)^2*T^(j+1) by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (z.trans_eq (by field_simp))
end RateBridge
end
section
-- Probability
namespace Probability
open RateBridge
theorem combine {I : Type} (p T N : ℤ) (s L m : ℕ) (J : List I) (M : I → ℤ)
    (hp : 0<p) (ht : 0<T) (hm : s ≤ m*s) (hj : J.length ≤ 3*s)
    (h : ∀ i ∈ J, 0≤M i ∧ M i≤T ∧ p*M i≤32*T)
    (a : |p*(p*(J.map M).sum-L*T)| ≤ 528*(s:ℤ)*T)
    (b : |p^2*(T*(J.map (fun i => T-M i)).prod-T^J.length*N)| ≤
      722955*(m:ℤ)*s*T^(J.length+1)) :
    |(N:ℝ)/T-Real.exp (-(L:ℝ)/p)| ≤ 725019*(m:ℝ)*s/(p:ℝ)^2 := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have t0 : 0 < (T:ℝ) := by exact_mod_cast ht
  have r (i : I) (hi : i ∈ J) := individual p T M i ht (h i hi)
  have u := ExpBound.uniform J _ _ p0 r
  have v := from_product p T N _ _ _ _ hp ht b
  rw [←RateBridge.mul J T M t0] at v
  have z := from_sum p T _ _ _ hp ht a
  rw [←RateBridge.add J T M] at z
  have q : 0 ≤ (J.map (rate T M)).sum := List.sum_nonneg (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (r i hi).1)
  have w := (ExpBound.lipschitz _ ((L:ℝ)/p) q (by positivity)).trans z
  rw [neg_div]
  refine (abs_sub_le _ _ _).trans (add_le_add v ((abs_sub_le _ _ _).trans (add_le_add u w)) |>.trans ?_)
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k : (J.length:ℝ) ≤ 3*s := by exact_mod_cast hj
  have j : (s:ℝ) ≤ m*s := by exact_mod_cast hm
  linarith
end Probability
end
section
-- AvoidLaw
open Farey Span Sample
namespace AvoidLaw
variable {R : Type} [Lean.Grind.Field R]
theorem recast {a b : ℤ} (h : Sizes.near a b) : |a| ≤ b := abs_le.mpr h
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:ℤ)) (n : ℕ) (hn : 7≤n)
    (S : List D) (f : family n S) :
    |(number l n (Exclude.avoid S) : ℝ)/(Totals.count l n:ℝ) -
      Real.exp (-(L n S:ℝ)/(l.length:ℝ))| ≤
      725019*(Windows.m n S:ℝ)*S.length/(l.length:ℝ)^2 := by
  let x : Frame R := ⟨(1,0),(0,1),by unfold Cuts.cross; dsimp; grind⟩
  let J := Charges.schedule n S
  let M := fun t => number l n (Reading.sees x t)
  have p := Charges.permutation n S
  have size := (Bank.size n hn S f).2.2
  have ht := (Sizes.estimate l nd full odd hp x n (by omega)).2.1
  have e : S.length ≤ Windows.m n S * S.length := by
    by_cases a : S=[]
    · simp [a]
    have b := Windows.nonempty n S f a
    exact Nat.le_mul_of_pos_left _ b
  have a := Intensity.original l nd full odd hp x n hn S f
  have b := Distant.product l nd full odd hp x n hn S f
  have eq : (J.map M).sum=Sieve.total (bank n S) M := (p.map M).sum_eq
  refine Probability.combine (l.length:ℤ) _ _ S.length (L n S) (Windows.m n S) J M (by omega) ht e
    (p.length_eq.le.trans size) ?_ ?_ (recast b)
  · intro i hi
    have u := Exclude.sizes l n nd full (Reading.sees x i)
    exact ⟨u.1,u.2,(SlotRate.original l nd full odd hp x n hn i ((Bank.original n hn S f).2 i (p.subset hi))).1⟩
  · rw [eq]
    exact recast a
end AvoidLaw
end
section
-- RawMass
open Lean.Grind Sieve Strata BitMass BitCost Diagonals
open scoped Classical
namespace RawMass
variable (p : Nat) [NeZero p] (n : Nat)
noncomputable def T : Int := (solutions p n).length
noncomputable def R : Int := ((solutions p n).filter rr).length
noncomputable def O : Int := ((solutions (2*p) n).filter (oc p)).length
noncomputable def F (S : List Span.D) : Int :=
  ((solutions p n).filter (fun w => !S.any (Arcs.flag w))).length
theorem complement : R p n=T p n-F p n (testList n) := by
  have a : R p n + F p n (testList n) = T p n := by
    rw [R,F,Labelled.mass,Labelled.mass,←Distance.add]
    have e : T p n=total (solutions p n) (fun _ => hit true) := by
      rw [←Labelled.mass,List.filter_eq_self.mpr (by simp)]
      rfl
    rw [e]
    apply Labelled.eq_total
    intro w hw
    obtain ⟨l,s⟩ := (sol_mem _ _ _).mp hw
    have t : rr w=(testList n).any (Arcs.flag w) := by
      apply Bool.eq_iff_iff.mpr
      rw [rr,decide_eq_true_eq,←l,Arcs.canonical _ s]
    rw [t]
    cases (testList n).any (Arcs.flag w) <;> rfl
  omega
theorem difference (u : W) :
    total (solutions p n) (fun v => obstruct (testList n) (Arcs.flag u) (Arcs.flag v)) =
    F p n (chosen n u)-F p n (testList n) := by
  have e (v : List (Fin p)) :
      obstruct (testList n) (Arcs.flag u) (Arcs.flag v) =
        1*hit (!(chosen n u).any (Arcs.flag v))-1*hit (!(testList n).any (Arcs.flag v)) := by
    have h : (chosen n u).any (Arcs.flag v) → (testList n).any (Arcs.flag v) := by
      rw [List.any_eq_true,List.any_eq_true]
      rintro ⟨d,m,t⟩
      exact ⟨d,(List.mem_filter.mp m).1,t⟩
    rw [obstruct,←List.any_filter]
    change hit ((testList n).any (Arcs.flag v) && !(chosen n u).any (Arcs.flag v)) = _
    cases a : (testList n).any (Arcs.flag v) <;> cases b : (chosen n u).any (Arcs.flag v) <;>
      simp_all [hit]
  simp only [e,Sieve.distribute]
  simp only [Int.one_mul,F,Labelled.mass]
theorem product (odd : p%2=1) (hn : 5≤n) :
    O p n=total (solutions 2 n) (fun u => F p n (chosen n u)-F p n (testList n)) := by
  rw [O,Labelled.product odd n hn]
  exact Labelled.eq_total _ _ _ (fun u _ => difference p n u)
theorem alphabet (q k : Nat) : Totals.alphabet (List.finRange q) k=words q k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [Totals.alphabet,words,cart,List.map_flatMap,List.map_map,Function.comp_def,ih]
def usable (K : Type) [Lean.Grind.Field K] := (2:K)≠0
theorem population (hp : Residues.prime p) (odd : p%2=1) :
    ∃ _inst : Lean.Grind.Field (Fin p), usable (Fin p) ∧
      T p n=Totals.count (List.finRange p) n ∧
      ∀ S, F p n S=Sample.number (List.finRange p) n (Exclude.avoid S) := by
  letI : Inv (Fin p) := ⟨Residues.inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*Residues.inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨Residues.power hp⟩
  letI : Lean.Grind.Field (Fin p) := Lean.Grind.Field.mk (fun _ _ => rfl) (Residues.nontrivial hp)
    (show Residues.inv hp 0 = 0 by simp [Residues.inv]) (fun {a} e => Residues.cancel hp a e)
    (fun a => Lean.Grind.Semiring.pow_zero a) (fun a n => Lean.Grind.Semiring.pow_succ a n) (Residues.neg_power hp)
  have e : Sample.population (List.finRange p) n=solutions p n := by
    unfold Sample.population solutions
    rw [alphabet]
  refine ⟨inferInstance,?_,?_,?_⟩
  · intro h
    have t := congrArg Fin.val h
    change 2%p=0 at t
    have := hp.1
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  · rw [←(Sample.sample _ (List.nodup_finRange p) List.mem_finRange n).2.1,e]
    rfl
  · intro S
    rw [Sample.number,e]
    rfl
theorem selection (u : W) (hn : 7≤n) :
    Span.family n (chosen n u) ∧ Span.L n (chosen n u)=cost n u := by
  have a := (Layout.full n hn).1
  exact ⟨⟨a.1.sublist List.filter_sublist,fun d m => a.2 d (List.mem_filter.mp m).1⟩,rfl⟩
theorem limits (S : List Span.D) (h : Span.family n S) (hn : 3≤n) :
    Windows.m n S≤n ∧ S.length≤n^2 := by
  constructor
  · unfold Windows.m Windows.points
    simpa using List.length_filter_le (fun i => S.any (fun e => decide (i=e.1 ∨ i=e.2))) (List.range n)
  have a : S ⊆ testList n := by
    rintro ⟨i,j⟩ m
    exact (Diagonals.exact_tests n i j).mpr (h.2 _ m)
  have c := List.Nodup.length_le_of_subset h.1 a
  rw [Diagonals.size n hn] at c
  exact Nat.le_trans c (Nat.le_trans (Nat.div_le_self _ _) (by rw [Nat.pow_two];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
end RawMass
end
section
-- PrimeMass
open Strata RawMass BitMass BitCost Diagonals FiniteAvg
open scoped Classical
namespace PrimeMass
variable (p : ℕ) [NeZero p] (n : ℕ)
noncomputable def P := (O p n:ℝ)/((b n:ℝ)*(T p n:ℝ))
noncomputable def Q := (R p n:ℝ)/(T p n:ℝ)
noncomputable def rate (S : List Span.D) := (F p n S:ℝ)/(T p n:ℝ)
theorem size (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n) :
    0<(T p n:ℝ) ∧ (T p n:ℝ)≤4*(p:ℝ)^(n-3) ∧
      |(p:ℝ)*((T p n:ℝ)-2*(p:ℝ)^(n-3))|≤6*(p:ℝ)^(n-3) := by
  obtain ⟨inst,h2,u,_⟩ := RawMass.population p n hp odd
  let base (K : Type) [Lean.Grind.Field K] : Farey.Frame K :=
    ⟨(1,0),(0,1),by unfold Cuts.cross;dsimp;grind⟩
  have a : 3≤((List.finRange p).length:ℤ) := by rw [List.length_finRange];have := hp.1;omega
  have e := Sizes.estimate _ (List.nodup_finRange p) List.mem_finRange h2 a (base (Fin p)) n (by omega)
  rw [List.length_finRange,←u,Sizes.main,ite_eq_right (by omega)] at e
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast e.2.1
  · exact_mod_cast e.2.2.2.1
  · rw [abs_le]
    exact_mod_cast e.2.2.2.2
theorem point (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n)
    (S : List Span.D) (hs : Span.family n S) :
    |rate p n S-Real.exp (-(Span.L n S:ℝ)/(p:ℝ))|≤
      725019*(Windows.m n S:ℝ)*S.length/(p:ℝ)^2 := by
  obtain ⟨inst,h2,u,v⟩ := RawMass.population p n hp odd
  have a : 3≤((List.finRange p).length:ℤ) := by rw [List.length_finRange];have := hp.1;omega
  have e := AvoidLaw.original _ (List.nodup_finRange p) List.mem_finRange h2 a n hn S hs
  rw [List.length_finRange,←u,←v] at e
  exact e
theorem bound (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n)
    (S : List Span.D) (hs : Span.family n S) :
    |rate p n S-Real.exp (-(Span.L n S:ℝ)/(p:ℝ))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by
  apply (point p n hp odd hn S hs).trans
  have k := RawMass.limits n S hs (by omega)
  rw [show 725019*(n:ℝ)^3=725019*n*(n:ℝ)^2 by ring]
  gcongr
  · exact k.1
  · exact_mod_cast k.2
theorem reduced (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n) :
    Q p n=1-rate p n (testList n) := by
  have a := (size p n hp odd hn).1
  rw [Q,rate,complement,Int.cast_sub,sub_div,div_self a.ne']
theorem obstruction (odd : p%2=1) (hn : 7≤n) :
    P p n=avg (solutions 2 n) (fun u => rate p n (chosen n u))-rate p n (testList n) := by
  have h := (MeanValue.positive n hn).1
  rw [P,RawMass.product p n odd (by omega),←div_div,←MeanValue.cast]
  simp only [Int.cast_sub,FiniteAvg.sub,constant _ h]
  unfold rate
  simp only [div_eq_mul_inv,←mul_comm ((T p n:ℝ)⁻¹),FiniteAvg.scale]
  ring
end PrimeMass
end
section
-- UniformLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace UniformLaw
theorem compare {X : Type} (J : List X) (hj : 0<J.length) (f g : X → ℝ) (e : ℝ)
    (h : ∀ u∈J, |f u-g u|≤e) : |avg J f-avg J g|≤e := by
  rw [←FiniteAvg.sub,abs_le]
  constructor
  · have t := mono J (fun _ => -e) (fun u => f u-g u) (fun u hu => (abs_le.mp (h u hu)).1)
    rwa [constant _ hj] at t
  · have t := mono J (fun u => f u-g u) (fun _ => e) (fun u hu => (abs_le.mp (h u hu)).2)
    rwa [constant _ hj] at t
variable (p : ℕ) [NeZero p] (n : ℕ)
theorem full (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |rate p n (testList n)-Real.exp (-α n/(p:ℝ))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by
  have h := Layout.full n hn
  have t := bound p n hp odd hn _ h.1
  rw [h.2.2,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat] at t
  exact t
theorem selected (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |avg (solutions 2 n) (fun u => rate p n (chosen n u))-
      avg (solutions 2 n) (fun u => Real.exp (-(L n u)/(p:ℝ)))|≤725019*(n:ℝ)^3/(p:ℝ)^2 := by
  apply compare _ (MeanValue.positive n hn).1
  intro u _
  have h := selection n u hn
  have t := bound p n hp odd hn _ h.1
  rw [h.2] at t
  exact t
theorem intermediate (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |P p n-(avg (solutions 2 n) (fun u => Real.exp (-(L n u)/(p:ℝ)))-
             Real.exp (-α n/(p:ℝ)))|≤1450038*(n:ℝ)^3/(p:ℝ)^2 := by
  rw [obstruction p n odd hn,abs_le]
  have a := abs_le.mp (full p n hp odd hn)
  have b := abs_le.mp (selected p n hp odd hn)
  simp only [div_eq_mul_inv] at a b ⊢
  constructor <;> linarith
theorem original (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |Q p n-(1-Real.exp (-α n/(p:ℝ)))|≤725019*(n:ℝ)^3/(p:ℝ)^2 ∧
    |P p n-(Real.exp (-(α n-a n)/(p:ℝ))-Real.exp (-α n/(p:ℝ)))|≤
      1450042*(n:ℝ)^3/(p:ℝ)^2 := by
  have a₁ := abs_le.mp (full p n hp odd hn)
  have e := abs_le.mp (intermediate p n hp odd hn)
  have hpos : 0<p := by have := hp.1;omega
  have t := abs_le.mp (AverageLaw.original n hn p (by positivity)).2.2.2
  rw [reduced p n hp odd (by omega),abs_le,abs_le]
  rw [←div_div] at t
  have v : 0≤(n:ℝ)^3/(p:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at a₁ e t v ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
end UniformLaw
end
section
-- LinearLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace LinearLaw
theorem coefficients (n : ℕ) (hn : 7≤n) :
    0≤α n ∧ α n≤(n:ℝ)^2 ∧ 0≤α n-a n ∧ α n-a n≤(n:ℝ)^2 ∧
    |a n|≤(n:ℝ)^2 ∧ |a n-(n:ℝ)^2/3|≤8*(n:ℝ) := by
  have z : 7≤(n:ℝ) := by exact_mod_cast hn
  have u := mean_error n hn
  have t : α n=(n:ℝ)^2-3*n := by unfold α;ring
  have v : 7*(n:ℝ)≤(n:ℝ)^2 := by nlinarith
  rw [abs_le,abs_le]
  refine ⟨?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
theorem quadratic (p x y : ℝ) (hp : 0<p) (hx : 0≤x) (hxy : x≤y) :
    |p*(p*(1-Real.exp (-x/p))-x)|≤y^2 := by
  have h := ExpBound.tangent (x/p) (by positivity)
  have u := mul_le_mul_of_nonneg_left h.1 (sq_nonneg p)
  have v := mul_le_mul_of_nonneg_left h.2 (sq_nonneg p)
  rw [show p^2*((x/p)^2/2)=x^2/2 by field_simp] at v
  rw [neg_div,abs_le]
  have w := pow_le_pow_left₀ hx hxy 2
  have e : p^2*(Real.exp (-(x/p))-(1-x/p))= -(p*(p*(1-Real.exp (-(x/p)))-x)) := by
    field_simp;ring
  rw [e] at u v
  constructor <;> linarith [sq_nonneg y]
theorem scale (p n q z c : ℝ) (hp : 0<p)
    (h : |q-z|≤c*n^3/p^2) : |p*(p*(q-z))|≤c*n^3 := by
  rw [←mul_assoc,←sq,abs_mul,abs_of_pos (sq_pos_of_pos hp),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h
theorem original (p : ℕ) [NeZero p] (n : ℕ)
    (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |(p:ℝ)*(p*Q p n-α n)|≤1500000*(n:ℝ)^4 ∧
    |(p:ℝ)*(p*P p n-a n)|≤1500000*(n:ℝ)^4 := by
  have k : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have e := UniformLaw.original p n hp odd hn
  have a₁ := abs_le.mp (scale _ _ _ _ _ k e.1)
  have a₂ := abs_le.mp (scale _ _ _ _ _ k e.2)
  have u := coefficients n hn
  have b₁ := abs_le.mp (quadratic _ _ _ k u.1 u.2.1)
  have b₂ := abs_le.mp (quadratic _ _ _ k u.2.2.1 u.2.2.2.1)
  have r : (n:ℝ)^3≤(n:ℝ)^4 := by
    rw [show 4=3+1 by rfl,pow_succ]
    have t : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    exact le_mul_of_one_le_right (by positivity) t
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [show 0≤(n:ℝ)^4 by positivity]
end LinearLaw
end
section
-- FixedLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace FixedLaw
theorem transfer (p : ℝ) (n : ℕ) (hp : 0<p) (hn : 7≤n) (t q x : ℝ)
    (ht : 0<t) (hu : t≤4*p^(n-3)) (te : |p*(t-2*p^(n-3))|≤6*p^(n-3))
    (hx : |x|≤(n:ℝ)^2) (eq : |p*(p*q-x)|≤1500000*(n:ℝ)^4) :
    |q*t-2*x*p^(n-4)|≤6000006*(n:ℝ)^4*p^(n-5) := by
  have i : p^(n-3)=p^(n-4)*p := by rw [←pow_succ];congr 1;omega
  have j : p^(n-3)=p^(n-5)*p^2 := by rw [←pow_add];congr 1;omega
  have r : (n:ℝ)^2≤(n:ℝ)^4 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1≤n by omega)) (by decide)
  have v : |p*(p*q-x)*t| ≤ 1500000*(n:ℝ)^4*(4*p^(n-3)) := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul eq hu ht.le (by positivity)
  have z : |x*(p*(t-2*p^(n-3)))|≤(n:ℝ)^4*(6*p^(n-3)) := by
    rw [abs_mul]
    exact mul_le_mul (hx.trans r) te (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [←abs_of_pos (sq_pos_of_pos hp),←abs_mul,abs_of_pos (sq_pos_of_pos hp),
    show (q*t-2*x*p^(n-4))*p^2=p*(p*q-x)*t+x*(p*(t-2*p^(n-3))) by rw [i];ring]
  refine (abs_add_le _ _).trans ((add_le_add v z).trans ?_)
  rw [j]
  exact le_of_eq (by ring)
theorem original (p : ℕ) [NeZero p] (n : ℕ)
    (hp : Residues.prime p) (odd : p%2=1) (hn : 7≤n) :
    |(R p n:ℝ)-2*α n*(p:ℝ)^(n-4)|≤6000006*(n:ℝ)^4*(p:ℝ)^(n-5) ∧
    |(O p n:ℝ)-2*(b n:ℝ)*a n*(p:ℝ)^(n-4)|≤6000006*(b n:ℝ)*(n:ℝ)^4*(p:ℝ)^(n-5) := by
  have k : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have y := (MeanValue.positive n hn).2
  have z := LinearLaw.coefficients n hn
  have e := LinearLaw.original p n hp odd hn
  have t := PrimeMass.size p n hp odd (by omega)
  have u := transfer _ _ k hn _ _ _ t.1 t.2.1 t.2.2 ((abs_of_nonneg z.1).le.trans z.2.1) e.1
  have v := transfer _ _ k hn _ _ _ t.1 t.2.1 t.2.2 z.2.2.2.2.1 e.2
  rw [Q,div_mul_cancel₀ _ t.1.ne'] at u
  refine ⟨u,?_⟩
  have m := mul_le_mul_of_nonneg_left v y.le
  rw [←abs_of_pos y,←abs_mul,abs_of_pos y,mul_sub,←mul_assoc,P,
    show (b n:ℝ)*((O p n:ℝ)/((b n:ℝ)*(T p n:ℝ)))*(T p n:ℝ)=(O p n:ℝ) by field_simp [t.1.ne']] at m
  ring_nf at m ⊢
  exact m
end FixedLaw
end
section
-- ScaledLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace ScaledLaw
theorem line (p n q x c : ℝ) (hp : 0<p) (hn : 0<n)
    (h : |p*(p*q-x)|≤1500000*n^4) (hx : |x-c*n^2|≤8*n) :
    |p*q/n^2-c|≤1500000*(n^2/p)+8/n := by
  rw [abs_mul,abs_of_pos hp] at h
  have b : |p*q-x|≤1500000*n^4/p := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  rw [show p*q/n^2-c=(p*q-x+(x-c*n^2))/n^2 by field_simp;ring,abs_div,
      abs_of_pos (sq_pos_of_pos hn)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add b hx)) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
theorem bounds (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) :
    |(p:ℝ)*Q p n/(n:ℝ)^2-1|≤1500000*((n:ℝ)^2/p)+8/(n:ℝ) ∧
    |(p:ℝ)*P p n/(n:ℝ)^2-1/3|≤1500000*((n:ℝ)^2/p)+8/(n:ℝ) := by
  have t : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have k : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have a₁ := LinearLaw.original p n hp odd hn
  have a₂ := (LinearLaw.coefficients n hn).2.2.2.2.2
  refine ⟨line _ _ _ _ _ t k a₁.1 ?_,line _ _ _ _ _ t k a₁.2 ?_⟩
  · rw [α,abs_le]
    constructor <;> linarith
  · rwa [one_div,inv_mul_eq_div]
theorem approach {X : Type} {l : Filter X} (f g : X → ℝ) (a : ℝ)
    (hg : Tendsto g l (𝓝 0)) (hf : ∀ᶠ i in l, |f i-a|≤g i) :
    Tendsto f l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hg
  simpa only [Real.norm_eq_abs] using hf
theorem means (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => a (n i)/α (n i)) atTop (𝓝 (1/3)) := by
  have v : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have g : Tendsto (fun i => 8/(n i:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using (tendsto_const_nhds (x:=(8:ℝ))).mul v
  have aux (f : ℕ → ℝ) (c : ℝ) (h : ∀ k : ℕ, 7≤k → |f k-c*(k:ℝ)^2|≤8*k) :
      Tendsto (fun i => f (n i)/(n i:ℝ)^2) atTop (𝓝 c) := by
    apply approach _ _ _ g
    filter_upwards [hn.eventually (eventually_ge_atTop 7)] with i hi
    have u : 0<(n i:ℝ) := by exact_mod_cast (show 0<n i by omega)
    rw [show f (n i)/(n i:ℝ)^2-c=(f (n i)-c*(n i:ℝ)^2)/(n i:ℝ)^2 by field_simp,
        abs_div,abs_of_pos (sq_pos_of_pos u)]
    exact (div_le_div_of_nonneg_right (h (n i) hi) (by positivity)).trans_eq (by field_simp)
  have y := aux a (1/3) (fun k hk => by
    rw [one_div,inv_mul_eq_div]
    exact (LinearLaw.coefficients k hk).2.2.2.2.2)
  have z := aux α 1 (fun k _ => by rw [α,abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k])
  have m := y.div z one_ne_zero
  rw [div_one] at m
  apply m.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have u : 0<(n i:ℝ) := by exact_mod_cast (show 0<n i by omega)
  exact div_div_div_cancel_right₀ (sq_pos_of_pos u).ne' _ _
end ScaledLaw
end
section
-- SparseLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Filter Topology
namespace SparseLaw
theorem conditional (p : ℕ) [NeZero p] (n : ℕ) (ht : T p n≠0) :
    P p n / Q p n=(O p n:ℝ)/((b n:ℝ)*(R p n:ℝ)) := by
  have z : (T p n:ℝ)≠0 := by exact_mod_cast ht
  rw [P,Q,←div_div,div_div_div_cancel_right₀ z,div_div]
theorem normalize (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) :
    ((p:ℝ)*P p n/(n:ℝ)^2)/((p:ℝ)*Q p n/(n:ℝ)^2)=
      (O p n:ℝ)/((b n:ℝ)*(R p n:ℝ)) := by
  have y : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  rw [div_div_div_cancel_right₀ (sq_pos_of_pos y).ne',mul_div_mul_left _ _ t.ne']
  apply conditional
  have k := (PrimeMass.size p n hp odd (by omega)).1
  exact_mod_cast k.ne'
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem scaled (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (n i:ℝ)^2/(p i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (p i:ℝ)*Q (p i) (n i)/(n i:ℝ)^2) atTop (𝓝 1) ∧
    Tendsto (fun i => (p i:ℝ)*P (p i) (n i)/(n i:ℝ)^2) atTop (𝓝 (1/3)) := by
  have v : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have g : Tendsto (fun i => 1500000*((n i:ℝ)^2/p i)+8/(n i:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,div_eq_mul_inv] using
      ((tendsto_const_nhds (x:=(1500000:ℝ))).mul h).add ((tendsto_const_nhds (x:=(8:ℝ))).mul v)
  have k := hn.eventually (eventually_ge_atTop 7)
  exact ⟨ScaledLaw.approach _ _ _ g (k.mono fun i hi =>
      (ScaledLaw.bounds _ _ (hp i) (odd i) hi).1),
    ScaledLaw.approach _ _ _ g (k.mono fun i hi =>
      (ScaledLaw.bounds _ _ (hp i) (odd i) hi).2)⟩
theorem original (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (n i:ℝ)^2/(p i:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, 0<(b (n i):ℝ)*(R (p i) (n i):ℝ)) ∧
    Tendsto (fun i => (O (p i) (n i):ℝ)/((b (n i):ℝ)*(R (p i) (n i):ℝ))) atTop (𝓝 (1/3)) := by
  have z := scaled p n hp odd hn h
  have k := hn.eventually (eventually_ge_atTop 7)
  constructor
  · filter_upwards [k,z.1.eventually_ne one_ne_zero] with i hi he
    have r : 0<(R (p i) (n i):ℝ) := by
      have a : 0≤(R (p i) (n i):ℝ) := by unfold R;positivity
      apply a.lt_of_ne
      intro e
      simp [Q,←e] at he
    exact mul_pos (MeanValue.positive (n i) hi).2 r
  · have t := z.2.div z.1 one_ne_zero
    rw [div_one] at t
    exact t.congr' (k.mono fun i hi => normalize _ _ (hp i) (odd i) hi)
end SparseLaw
end
section
-- ShortSpan
open Lean.Grind Sieve Strata BitMass Diagonals RawMass Sample
open scoped Classical
namespace ShortSpan
theorem union {X : Type} (s : List X) (f g : X → Bool) :
    ((s.filter (fun x => f x || g x)).length:Int) ≤
      ((s.filter f).length:Int)+((s.filter g).length:Int) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    cases a : f x <;> cases b : g x <;> simp [a,b] <;> omega
theorem all_cuts {K : Type} [Lean.Grind.Field K] (l : List K) (nd : l.Nodup) (full : ∀ t, t∈l)
    (odd : (2:K)≠0) (hp : 3≤(l.length:Int)) (n : Nat) (S : List Span.D)
    (hs : ∀ d∈S, Span.proper n d) :
    (l.length:Int)*number l n (fun w => S.any (Arcs.flag w)) ≤
      S.length*(32*Totals.count l n) := by
  induction S with
  | nil =>
    have e : (Sample.population l n).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [number,e]
  | cons d S ih =>
    have h := ih (fun e m => hs e (List.mem_cons_of_mem _ m))
    have hd := hs d (by simp)
    obtain ⟨i,j⟩ := d
    have q := hd
    simp only [Span.proper,Frieze.diagonal] at q
    let x : Farey.Frame K := ⟨(1,0),(0,1),by unfold Cuts.cross;dsimp;grind⟩
    have u := (Single.chord_rate l nd full odd hp x i (j-i) (n-(j-i))
      (by omega) (by omega) (by omega)).2.1
    rw [show j-i+(n-(j-i))=n by omega] at u
    have e : number l n (fun w => Arcs.flag w (i,j))=number l n (E x i (j-i)) := by
      apply SlotRate.congruent
      intro w len _
      rw [←Replace.from_word x (i,j) w (by rw [len];exact hd)]
      simp only [Reading.ordinary,Orbit.link,Orbit.vertex,Segment.gate,E,len,
        Nat.mod_eq_of_lt (show i<n by omega),Nat.mod_eq_of_lt (show j<n by omega),
        show i+(j-i)=j by omega]
      rfl
    rw [←e] at u
    have v := union (Sample.population l n) (fun w => Arcs.flag w (i,j)) (fun w => S.any (Arcs.flag w))
    have t := Int.mul_le_mul_of_nonneg_left v (Int.natCast_nonneg l.length)
    simp only [List.any_cons,number,List.length_cons,Int.natCast_add,Int.natCast_one] at h u ⊢
    grind
theorem split {K : Type} [Lean.Grind.Field K] (l : List K) (n : Nat) :
    number l n (fun w => (testList n).any (Arcs.flag w)) +
    number l n (Exclude.avoid (testList n))=((Sample.population l n).length:Int) := by
  have v : ∀ s : List (List K), ∀ g : List K → Bool,
      ((s.filter g).length:Int)+((s.filter fun w => !g w).length:Int)=(s.length:Int) := by
    intro s g
    induction s with
    | nil => simp
    | cons w s ih => cases e : g w <;> simp [e] <;> omega
  have u := v (Sample.population l n) (fun w => (testList n).any (Arcs.flag w))
  exact u
theorem original (p : Nat) [NeZero p] (n : Nat) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) :
    (p:Int)*R p n≤(testList n).length*(32*T p n) ∧ O p n≤b n*R p n := by
  obtain ⟨inst,h2,t,f⟩ := RawMass.population p n hp odd
  have a : 3≤((List.finRange p).length:Int) := by rw [List.length_finRange];have := hp.1;omega
  have h := all_cuts _ (List.nodup_finRange p) List.mem_finRange h2 a n (testList n)
    (by rintro ⟨i,j⟩ m;exact (exact_tests n _ _).mp m)
  have u := split (List.finRange p) n
  rw [←f,(sample _ (List.nodup_finRange p) List.mem_finRange n).2.1,←t] at u
  rw [List.length_finRange,←t] at h
  constructor
  · rw [RawMass.complement]
    rw [←u] at h ⊢
    rw [Int.add_sub_cancel]
    exact h
  · have k := reduced_partition odd (solutions (2*p) n) (by
      intro w m;rw [((sol_mem _ _ _).mp m).1];exact hn)
    rw [projected odd n rr] at k
    simp only [O,b,R,←Int.natCast_mul]
    omega
end ShortSpan
end
section
-- TailCuts
open Sieve Strata BitMass Diagonals RawMass BitCost BitSquare
open scoped Classical
namespace TailCuts
theorem antitone (p : Nat) [NeZero p] (n : Nat) (U V : List Span.D) (h : U⊆V) :
    F p n V≤F p n U := by
  unfold F
  apply Int.ofNat_le.mpr
  apply List.Nodup.length_le_of_subset ((sol_nd p n).sublist List.filter_sublist)
  intro w m
  obtain ⟨hw,t⟩ := List.mem_filter.mp m
  refine List.mem_filter.mpr ⟨hw,?_⟩
  simp only [Bool.not_eq_true',←Bool.not_eq_true,List.any_eq_true] at t ⊢
  rintro ⟨d,e,g⟩
  exact t ⟨d,h e,g⟩
theorem subset (n k : Nat) (w : W) (hw : w∈solutions 2 n)
    (hn : 7≤n) (hk : 3≤k) (le : k≤n) :
    let U := subcuts k w
    Span.family n U ∧ U ⊆ chosen n w ∧ Windows.m n U≤k ∧ U.length≤k^2 ∧
    (k:Int)*k-5*(k:Int)≤2*(Span.L n U:Int) := by
  have t := BitSpread.tail n k w hw hk le
  have m : Span.family k (subcuts k w) := by
    refine ⟨t.1,?_⟩
    rintro ⟨i,j⟩ h
    exact (exact_tests k i j).mp (List.mem_filter.mp h).1
  have u := RawMass.selection n w hn
  refine ⟨⟨t.1,fun d h => u.1.2 d (t.2.1 h)⟩,t.2.1,?_,(limits k _ m hk).2,?_⟩
  · unfold Windows.m
    have h : Windows.points n (subcuts k w) ⊆ List.range k := by
      intro i hi
      obtain ⟨⟨a,b⟩,mem,c⟩ := List.any_eq_true.mp (List.mem_filter.mp hi).2
      have d := m.2 (a,b) mem
      simp only [Span.proper,Frieze.diagonal,decide_eq_true_eq] at c d
      rw [List.mem_range]
      omega
    have a := List.Nodup.length_le_of_subset (List.nodup_range.sublist List.filter_sublist) h
    rw [List.length_range] at a
    exact a
  · simp only [Span.L]
    omega
end TailCuts
end
section
-- Repeats
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace Repeats
variable {K : Type} [Lean.Grind.Field K]
theorem read (x : Frame K) (v : List K) (i j : Nat) (h : Frieze.diagonal v.length i j) :
    Arcs.flag v (i,j)=edge (visit x v i) (visit x v j) := by
  rw [←Replace.from_word x (i,j) v h]
  unfold Frieze.diagonal at h
  simp only [Reading.ordinary,Orbit.link,Orbit.vertex,Segment.gate,
    Nat.mod_eq_of_lt (show i<v.length by omega),Nat.mod_eq_of_lt (show j<v.length by omega)]
  rfl
theorem changed (x y u v : Frame K) (a : same x.x y.x) (b : same u.x v.x) :
    edge x u=edge y v := Orbit.gate_change x y u v false a b
theorem forward (n : Nat) (hn : 5≤n) (u : W) (v : List K) (x : Frame K)
    (hu : u∈solutions 2 n) (hv : v.length=n) (i j : Nat) (hi : i<j) (hj : j<n)
    (eq : col u i=col u j) (r : same (visit x v i).x (visit x v j).x) :
    ∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true := by
  obtain ⟨len,s⟩ := (sol_mem _ _ _).mp hu
  have k : i+1<j := by
    have h := BitColour.next u s i (by omega)
    by_cases e : i+1<j
    · exact e
    rw [show j=i+1 by omega] at eq
    contradiction
  have step (l : Nat) (hl : l<n) : edge (visit x v l) (visit x v (l+1))=true :=
    decide_eq_true (adjacent x v l (by omega))
  have rev := (Delete.same_iff _ _ _ r).mp (show same (visit x v i).x (visit x v i).x from Or.inl rfl)
  have get (a b : Nat) (p : Frieze.diagonal n a b) (c : col u a≠col u b)
      (f : edge (visit x v a) (visit x v b)=true) :
      ∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true := by
    exact ⟨(a,b),(exact_tests n a b).mpr p,
      (BitColour.read u s a b (by rw [len];exact p)).mpr c,
      (read x v a b (by rw [hv];exact p)).trans f⟩
  by_cases a : i+2<j
  · obtain ⟨l,hl⟩ : ∃ l,j=l+1 := ⟨j-1,by omega⟩
    subst j
    refine get i l (by unfold Frieze.diagonal;omega) ?_ ?_
    · rw [eq]
      exact Ne.symm (BitColour.next u s l (by omega))
    · rw [changed _ _ _ _ r (Or.inl rfl),Delete.sym_edge]
      exact step l (by omega)
  by_cases b : j+1<n
  · refine get i (j+1) (by unfold Frieze.diagonal;omega) ?_ ?_
    · rw [eq]
      exact BitColour.next u s j (by omega)
    · rw [changed _ _ _ _ r (Or.inl rfl)]
      exact step j hj
  obtain ⟨l,hl⟩ : ∃ l,i=l+1 := ⟨i-1,by omega⟩
  subst i
  refine get l j (by unfold Frieze.diagonal;omega) ?_ ?_
  · rw [←eq]
    exact BitColour.next u s l (by omega)
  · rw [changed _ _ _ _ (Or.inl rfl) rev]
    exact step l (by omega)
end Repeats
end
section
-- Capacity
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace Capacity
variable {K : Type} [Lean.Grind.Field K]
theorem colours (u : W) (h : solution u) (i : Nat) :
    col u i ∈ [BitColour.red,blue,green] := by
  have t := Frequencies.unit u h i
  simp only [Frequencies.mark,hit,decide_eq_true_eq] at t
  simp
  grind
theorem representatives (X : List (Frame K)) (h : Delete.transversal X) (v : Frame K) :
    ∃ y ∈ X, same v.x y.x := by
  have t := h v
  rw [←Labelled.mass] at t
  have a : X.filter (fun w => v==w)≠[] := by
    intro e
    rw [e] at t
    simp at t
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ a
  obtain ⟨b,c⟩ := List.mem_filter.mp m
  exact ⟨y,b,of_decide_eq_true c⟩
theorem pairs (l : List K) (nd : l.Nodup) (full : ∀ t, t∈l) (odd : (2:K)≠0)
    (n : Nat) (hn : 5≤n) (u : W) (v : List K) (x : Frame K)
    (hu : u∈solutions 2 n) (hv : v.length=n)
    (irr : ¬∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true) :
    2*(n:Int)≤3*((l.length:Int)^2-1) := by
  obtain ⟨X,h⟩ := Delete.transversal_exists l full
  let y := fun i => Classical.choose (representatives X h (visit x v i))
  have a (i : Nat) : y i ∈ X ∧ same (visit x v i).x (y i).x :=
    Classical.choose_spec (representatives X h (visit x v i))
  let f := fun i => (col u i,y i)
  have k (i j : Nat) (lt : i<j) (hj : j<n) (e : f i=f j) : False := by
    have c : col u i=col u j := congrArg Prod.fst e
    have r : y i=y j := congrArg Prod.snd e
    have z := (a j).2
    rw [←r] at z
    have b := (Delete.same_iff _ _ _ z).mp (show same (visit x v j).x (visit x v j).x from Or.inl rfl)
    exact irr (Repeats.forward n hn u v x hu hv i j lt hj c ((Delete.same_iff _ _ _ (a i).2).mpr b))
  have d : ((List.range n).map f).Nodup := by
    apply nodup_map _ _ List.nodup_range
    intro i mi j mj e
    have ci := List.mem_range.mp mi
    have cj := List.mem_range.mp mj
    by_cases b : i<j
    · exact False.elim (k i j b cj e)
    by_cases r : j < i
    · exact False.elim (k j i r ci e.symm)
    omega
  have b : (List.range n).map f ⊆ cart [BitColour.red,blue,green] X := by
    intro z m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact (cart_mem _ _ _ _).mpr ⟨colours u ((sol_mem _ _ _).mp hu).2 i,(a i).1⟩
  have g := List.Nodup.length_le_of_subset d b
  rw [List.length_map,List.length_range,cart_size] at g
  change n≤3*X.length at g
  have t := (Delete.sizes l nd full odd X h x).1
  omega
end Capacity
end
section
-- LengthBound
open Lean.Grind Cuts Farey Sieve Strata BitMass BitColour Diagonals Around
open scoped Classical
namespace LengthBound
variable (p : Nat) [NeZero p] (n : Nat)
theorem original (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n)
    (w : List (Fin (2*p))) (hw : w∈solutions (2*p) n) (irr : ¬reducible w) :
    2*(n:Int)≤3*((p:Int)^2-1) := by
  letI : Inv (Fin p) := ⟨Residues.inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*Residues.inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨Residues.power hp⟩
  letI : Lean.Grind.Field (Fin p) := Lean.Grind.Field.mk (fun _ _ => rfl) (Residues.nontrivial hp)
    (show Residues.inv hp 0 = 0 by simp [Residues.inv]) (fun {a} e => Residues.cancel hp a e)
    (fun a => Lean.Grind.Semiring.pow_zero a) (fun a n => Lean.Grind.Semiring.pow_succ a n) (Residues.neg_power hp)
  have ne : (2:Fin p)≠0 := by
    intro e
    have a := congrArg Fin.val e
    change 2%p=0 at a
    have := hp.1
    rw [Nat.mod_eq_of_lt (by omega)] at a
    omega
  let u := (splitWord p w).1
  let v := (splitWord p w).2
  have q : (u,v)∈cart (solutions 2 n) (solutions p n) :=
    (crt_perm odd n).subset (List.mem_map_of_mem hw)
  obtain ⟨hu,hv⟩ := (cart_mem _ _ _ _).mp q
  have h : ¬∃ d∈testList n, Arcs.flag u d=true ∧ Arcs.flag v d=true := by
    rintro ⟨d,m,a,b⟩
    obtain ⟨e,s⟩ := (sol_mem _ _ _).mp hw
    apply irr
    rw [←Arcs.canonical _ s,e,List.any_eq_true]
    exact ⟨d,m,(Arcs.common_flag odd w d).trans (Bool.and_eq_true_iff.mpr ⟨a,b⟩)⟩
  let base (K : Type) [Lean.Grind.Field K] : Frame K := ⟨(1,0),(0,1),by unfold Cuts.cross;dsimp;grind⟩
  let x := base (Fin p)
  have g := Capacity.pairs _ (List.nodup_finRange p) List.mem_finRange ne n hn u v x hu
    ((sol_mem _ _ _).mp hv).1 h
  rw [List.length_finRange] at g
  exact g
theorem vanish (hp : Residues.prime p) (odd : p%2=1) (hn : 5≤n)
    (h : 3*((p:Int)^2-1)<2*(n:Int)) : RawMass.O p n=0 := by
  unfold RawMass.O
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro w m
  have t : reducible w := Classical.byContradiction fun e => by
    have := original p n hp odd hn w m e
    omega
  simp [oc,rr,t]
end LengthBound
end
section
-- Shape
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
namespace Shape
noncomputable def decay (t : ℝ) := Real.exp (-t)
noncomputable def f (t : ℝ) := decay (2*t/3)-decay t
noncomputable def g (t : ℝ) := 1-decay t
noncomputable def ratio (p n : ℕ) := (n:ℝ)^2/(p:ℝ)
theorem profile (t : ℝ) (ht : 0≤t) : 0≤f t ∧ f t≤g t ∧ 0≤g t ∧ g t≤t := by
  have a : decay t≤decay (2*t/3) := Real.exp_le_exp.mpr (by linarith)
  have b : decay (2*t/3)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have d : 1-t≤decay t := by unfold decay;linarith [(ExpBound.tangent t ht).1]
  unfold f g
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem probabilities (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) : 0≤P p n ∧ P p n≤Q p n ∧
      (p:ℝ)*Q p n≤(testList n).length*(32:ℝ) := by
  have a := ShortSpan.original p n hp odd hn
  have b₁ : 0<(b n:ℝ) := by exact_mod_cast (BitError.positive n (by omega)).1
  have t := (PrimeMass.size p n hp odd hn).1
  have e : (O p n:ℝ)≤(b n:ℝ)*(R p n:ℝ) := by exact_mod_cast a.2
  have u : (p:ℝ)*(R p n:ℝ)≤(testList n).length*(32*(T p n:ℝ)) := by exact_mod_cast a.1
  have v : 0≤(O p n:ℝ) := by unfold O;positivity
  rw [P,Q,←div_div]
  refine ⟨by positivity,div_le_div_of_nonneg_right ((div_le_iff₀ b₁).mpr (by rwa [mul_comm])) t.le,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ t,mul_assoc]
  exact u
theorem short (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) (hs : n≤6) :
    |P p n-f (ratio p n)|≤80*(n:ℝ)/p ∧ |Q p n-g (ratio p n)|≤80*(n:ℝ)/p := by
  have u := probabilities p n hp odd hn
  have a := profile (ratio p n) (by unfold ratio;positivity)
  have h : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have m : (testList n).length≤9 := by
    rw [Diagonals.size _ (by omega)]
    rcases (show n=5 ∨ n=6 by omega) with rfl|rfl <;> decide
  have b : Q p n≤80*(n:ℝ)/p := by
    rw [le_div_iff₀ h]
    have r : ((testList n).length:ℝ)≤9 := by exact_mod_cast m
    have z : 5≤(n:ℝ) := by exact_mod_cast hn
    linarith [u.2.2]
  have c : ratio p n≤80*(n:ℝ)/p := by
    apply div_le_div_of_nonneg_right _ h.le
    have r : (n:ℝ)≤6 := by exact_mod_cast hs
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
end Shape
end
section
-- CompactLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
namespace CompactLaw
noncomputable def budget (c : ℝ) := 1450042*c^3+80*c
theorem decay_error (p x y a : ℝ) (hp : 0<p) (hx : 0≤x) (hy : 0≤y) (h : |x-y|≤a) :
    |Real.exp (-x/p)-decay (y/p)|≤a/p := by
  rw [neg_div]
  refine (ExpBound.lipschitz _ _ (by positivity) (by positivity)).trans ?_
  rw [←sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le
theorem all (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) :
    let E := 1450042*(n:ℝ)^3/(p:ℝ)^2+80*(n:ℝ)/p
    |P p n-f (ratio p n)|≤E ∧ |Q p n-g (ratio p n)|≤E := by
  dsimp only
  by_cases h : 7≤n
  · have k : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
    have z := LinearLaw.coefficients n h
    have u := UniformLaw.original p n hp odd h
    have v := abs_le.mp (decay_error _ (α n) ((n:ℝ)^2) (3*n) k z.1 (by positivity)
      (by rw [α,abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]))
    have w := abs_le.mp (decay_error _ (α n-a n) (2*(n:ℝ)^2/3) (14*n/3) k z.2.2.1 (by positivity)
      (by rw [abs_sub_comm,abs_of_nonneg (mean_error n h).1];exact (mean_error n h).2))
    have e := abs_le.mp u.1
    have d := abs_le.mp u.2
    rw [f,g,ratio,show 2*((n:ℝ)^2/p)/3=2*n^2/3/(p:ℝ) by ring,abs_le,abs_le]
    have t : 0≤(n:ℝ)/p := by positivity
    have r : 0≤(n:ℝ)^3/(p:ℝ)^2 := by positivity
    simp only [div_eq_mul_inv] at v w e d t r ⊢
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · have e := Shape.short p n hp odd hn (by omega)
    exact ⟨e.1.trans (le_add_of_nonneg_left (by positivity)),e.2.trans (le_add_of_nonneg_left (by positivity))⟩
theorem scale (p n : ℝ) (hp : 0<p) (hn : 0≤n) (c : ℝ) (h : n≤c*Real.sqrt p) :
    1450042*n^3/p^2+80*n/p ≤ budget c / Real.sqrt p := by
  have k := Real.sqrt_pos.mpr hp
  have b := (div_le_iff₀ k).mpr h
  have a : budget (n/Real.sqrt p)≤budget c := by
    unfold budget
    gcongr
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right a k.le)
  unfold budget
  conv_lhs => rw [←Real.sq_sqrt hp.le]
  field_simp
theorem original (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 5≤n) (c : ℝ) (h : (n:ℝ)≤c*Real.sqrt p) :
    |P p n-f (ratio p n)|≤budget c/Real.sqrt p ∧
    |Q p n-g (ratio p n)|≤budget c/Real.sqrt p := by
  have k : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have t := scale _ _ k (Nat.cast_nonneg n) c h
  have e := CompactLaw.all p n hp odd hn
  exact ⟨e.1.trans t,e.2.trans t⟩
end CompactLaw
end
section
-- OuterLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open CompactLaw BitSquare
namespace OuterLaw
theorem upper (x y e : ℝ) (hx : 0≤x) (he : 0≤e) (h : y≤x+e) :
    decay x≤decay y+e := by
  unfold decay
  rcases le_total x y with hxy|hxy
  · linarith [ExpBound.one_sided x y hx hxy]
  · have t : Real.exp (-x)≤Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    linarith
theorem rounding (p c k x : ℝ) (hp : 0<p) (hk : 3≤k)
    (le : k≤c*Real.sqrt p) (lt : c*Real.sqrt p<k+1) (hx : k*k-5*k≤2*x) :
    c^2/2≤x/p+4*c/Real.sqrt p := by
  have hs := Real.sqrt_pos.mpr hp
  have e : (c*Real.sqrt p)^2=c^2*p := by rw [mul_pow,Real.sq_sqrt hp.le]
  have h : 4*c/Real.sqrt p=4*(c*Real.sqrt p)/p := by
    conv_rhs => rw [show 4*(c*Real.sqrt p)=4*c*Real.sqrt p by ring]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [h,←add_div,le_div_iff₀ hp]
  have t := pow_le_pow_left₀ (show 0≤c*Real.sqrt p by linarith) lt.le 2
  rw [e] at t
  nlinarith
theorem error (p c k : ℝ) (hp : 0<p) (hc : 0≤c) (hk : 0≤k) (le : k≤c*Real.sqrt p) :
    725019*k^3/p^2+4*c/Real.sqrt p≤budget c/Real.sqrt p := by
  have s := Real.sqrt_pos.mpr hp
  have a : 725019*k^3/p^2≤725019*c^3/Real.sqrt p := by
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk le 3) (by norm_num : (0:ℝ)≤725019)) (sq_nonneg p)) ?_
    conv_lhs => rw [show p^2=(Real.sqrt p)^4 by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt hp.le]]
    exact le_of_eq (by field_simp)
  apply (add_le_add_left a _).trans
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ s.le
  unfold budget
  linarith [pow_nonneg hc 3]
theorem word (p : ℕ) [NeZero p] (n k : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) (hk : 3≤k) (hkn : k≤n) (c : ℝ) (hc : 0≤c)
    (le : (k:ℝ)≤c*Real.sqrt p) (lt : c*Real.sqrt p<(k:ℝ)+1)
    (w : W) (hw : w∈solutions 2 n) :
    rate p n (chosen n w)≤decay (c^2/2)+budget c/Real.sqrt p := by
  have u := TailCuts.subset n k w hw hn hk hkn
  let U := subcuts k w
  have t := (PrimeMass.size p n hp odd (by omega)).1
  have h : 0<(p:ℝ) := by have := hp.1;exact_mod_cast (show 0<p by omega)
  have a : rate p n (chosen n w)≤rate p n U :=
    div_le_div_of_nonneg_right (by exact_mod_cast TailCuts.antitone p n U _ u.2.1) t.le
  have b := (abs_le.mp (PrimeMass.point p n hp odd hn U u.1)).2
  have m : 725019*(Windows.m n U:ℝ)*U.length/(p:ℝ)^2 ≤ 725019*(k:ℝ)^3/(p:ℝ)^2 := by
    rw [show 725019*(k:ℝ)^3=725019*k*(k:ℝ)^2 by ring]
    gcongr
    · exact u.2.2.1
    · exact_mod_cast u.2.2.2.1
  have j := rounding p c k (Span.L n U) h (by exact_mod_cast hk) le lt
    (by exact_mod_cast u.2.2.2.2)
  have v := upper _ _ _ (by positivity) (by positivity) j
  rw [neg_div] at b
  unfold decay at v ⊢
  linarith only [a,b,m,v,error _ _ _ h hc (Nat.cast_nonneg k) le]
theorem original (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (hn : 7≤n) (c : ℝ) (hc : 0≤c)
    (hk : 3≤⌊c*Real.sqrt p⌋₊) (le : ⌊c*Real.sqrt p⌋₊≤n) :
    P p n≤decay (c^2/2)+budget c/Real.sqrt p := by
  have a := word p n _ hp odd hn hk le c hc
    (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
  have r := FiniteAvg.mono (solutions 2 n) _ (fun _ => decay (c^2/2)+budget c/Real.sqrt p) a
  rw [constant _ (MeanValue.positive n hn).1] at r
  have z : 0≤rate p n (testList n) := by unfold rate F T;positivity
  rw [obstruction p n odd hn]
  exact (sub_le_self _ z).trans r
end OuterLaw
end
section
-- Regimes
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open CompactLaw
namespace Regimes
theorem root (p : ℕ → ℕ) (h : Tendsto p atTop atTop) :
    Tendsto (fun i => Real.sqrt (p i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
theorem vanishing (p : ℕ → ℕ) (h : Tendsto p atTop atTop) (c : ℝ) :
    Tendsto (fun i => c/Real.sqrt (p i)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using ((root p h).inv_tendsto_atTop.const_mul c)
theorem threshold (p n : ℕ) (hp : 0<p) (c : ℝ) (hc : 0≤c) :
    ratio p n ≤ c^2 ↔ (n:ℝ)≤c*Real.sqrt p := by
  have u : 0<(p:ℝ) := by exact_mod_cast hp
  rw [ratio,div_le_iff₀ u,show c^2*p=(c*Real.sqrt p)^2 by rw [mul_pow,Real.sq_sqrt u.le]]
  exact ⟨fun h => le_of_sq_le_sq h (by positivity),fun h => pow_le_pow_left₀ (by positivity) h 2⟩
theorem lift {X : Type} {l : Filter X} (u v e : X → ℝ) (a : ℝ)
    (hv : Tendsto v l (𝓝 a)) (he : Tendsto e l (𝓝 0)) (b : ∀ᶠ i in l, |u i-v i|≤e i) :
    Tendsto u l (𝓝 a) := by
  have t := ScaledLaw.approach (fun i => u i-v i) e 0 he (by simpa using b)
  simpa using t.add hv
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem finite (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (hn : ∀ᶠ i in atTop, 5≤n i)
    (t : ℝ) (ht : 0≤t) (r : Tendsto (fun i => ratio (p i) (n i)) atTop (𝓝 t)) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 (f t)) ∧
    Tendsto (fun i => Q (p i) (n i)) atTop (𝓝 (g t)) := by
  have e := vanishing p h (budget (t+1))
  have a := r.eventually_lt_const (show t<(t+1)^2 by nlinarith [sq_nonneg t])
  have m := (hn.and a).mono fun i hi =>
    CompactLaw.original _ _ (hp i) (odd i) hi.1 (t+1)
      ((threshold _ _ (by have := (hp i).1;omega) _ (by linarith)).mp hi.2.le)
  exact ⟨lift _ _ _ _ ((((r.const_mul 2).div_const 3).neg.rexp).sub r.neg.rexp) e
      (m.mono fun i hi => hi.1),
    lift _ _ _ _ (tendsto_const_nhds.sub r.neg.rexp) e (m.mono fun i hi => hi.2)⟩
theorem distant (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (hn : ∀ᶠ i in atTop, 5≤n i)
    (r : Tendsto (fun i => ratio (p i) (n i)) atTop atTop) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 0) := by
  have d : Tendsto (fun c : ℝ => decay (c^2/2)) atTop (𝓝 0) := by
    have t : Tendsto (fun c : ℝ => c^2/2) atTop atTop := by
      simpa only [div_eq_mul_inv] using (tendsto_pow_atTop (by decide : 2≠0)).atTop_mul_const
        (by norm_num : 0<(2:ℝ)⁻¹)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
  rw [tendsto_order]
  constructor
  · intro b hb
    exact hn.mono fun i hi => hb.trans_le (Shape.probabilities _ _ (hp i) (odd i) hi).1
  intro b hb
  obtain ⟨c,hc,small⟩ := ((eventually_gt_atTop 0).and (d.eventually_lt_const hb)).exists
  have k := ((root p h).const_mul_atTop hc).eventually (eventually_ge_atTop 7)
  have v := (vanishing p h (budget c)).eventually_lt_const (sub_pos.mpr small)
  filter_upwards [k,v,r.eventually (eventually_gt_atTop (c^2))] with i hi hv hr
  have u := mt (threshold (p i) (n i) (by have := (hp i).1;omega) c hc.le).mpr (not_le.mpr hr)
  have a : 7≤⌊c*Real.sqrt (p i)⌋₊ := Nat.le_floor (by simpa using hi)
  have z := ((Nat.floor_lt (by positivity)).mpr (lt_of_not_ge u)).le
  exact (OuterLaw.original _ _ (hp i) (odd i) (le_trans a z) c hc.le (by omega) z).trans_lt (by linarith)
end Regimes
end
section
-- PeakShape
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
namespace PeakShape
noncomputable def τ := 3*Real.log (3/2)
noncomputable def z (t : ℝ) := Real.exp (-(t/3))
theorem location : 1≤τ ∧ τ≤2 ∧ z τ=2/3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  have r := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [show (2:ℝ)/3=(3/2:ℝ)⁻¹ by norm_num,Real.log_inv] at h
  unfold τ z
  refine ⟨by linarith,by linarith,?_⟩
  rw [show 3*Real.log (3/2)/3=Real.log (3/2) by ring,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num
theorem gap (t : ℝ) :
    decay t=(z t)^3 ∧ 4/27-f t=(z t-2/3)^2*(z t+1/3) := by
  have a : decay t=(z t)^3 := by
    unfold decay z
    rw [←Real.exp_natCast_mul];push_cast;congr 1;ring
  have b : decay (2*t/3)=(z t)^2 := by
    unfold decay z
    rw [←Real.exp_natCast_mul];push_cast;congr 1;ring
  refine ⟨a,?_⟩
  rw [f,a,b]
  ring
theorem peak : f τ=4/27 ∧ g τ=19/27 := by
  obtain ⟨a,b⟩ := gap τ
  rw [location.2.2] at a b
  rw [g,a]
  constructor <;> linarith
theorem unique (t : ℝ) :
    f t≤4/27 ∧ (f t=4/27 ↔ t=τ) ∧ |z t-2/3|≤Real.sqrt (3*(4/27-f t)) := by
  have a : 0<z t := Real.exp_pos _
  have h := (gap t).2
  have k : (z t-2/3)^2≤3*(4/27-f t) := by
    rw [h]
    linarith [mul_nonneg (sq_nonneg (z t-2/3)) a.le]
  have y : 0≤3*(4/27-f t) := (sq_nonneg _).trans k
  refine ⟨by linarith,⟨?_,by rintro rfl;exact peak.1⟩,?_⟩
  · intro he
    have e : z t=z τ := by rw [location.2.2];nlinarith [sq_nonneg (z t-2/3)]
    rw [z,z,Real.exp_eq_exp] at e
    linarith
  · rw [Real.le_sqrt (abs_nonneg _) y,sq_abs]
    exact k
theorem regular (s t : ℝ) (hs : 0≤s) (ht : 0≤t) : |f s-f t|≤2*|s-t| := by
  have a := abs_le.mp (ExpBound.lipschitz s t hs ht)
  have b := ExpBound.lipschitz (2*s/3) (2*t/3) (by positivity) (by positivity)
  rw [show 2*s/3-2*t/3=2/3*(s-t) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)] at b
  unfold f decay
  rw [abs_le]
  constructor <;> linarith [abs_le.mp b,abs_nonneg (s-t)]
end PeakShape
end
section
-- Nearest
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
namespace Nearest
noncomputable def candidate (p : ℕ) := ⌊Real.sqrt (τ*p)+1/2⌋₊
noncomputable def K := budget 4+6
theorem sample (p : ℕ) (h : 100≤p) :
    let j := candidate p
    5≤j ∧ (j:ℝ)≤4*Real.sqrt p ∧ |(j:ℝ)-Real.sqrt (τ*p)|≤1/2 ∧
      |ratio p j-τ|≤3/Real.sqrt p := by
  let y := Real.sqrt (τ*p)
  let s := Real.sqrt p
  let j := candidate p
  have hp : 100≤(p:ℝ) := by exact_mod_cast h
  have t : 0<τ := by linarith [location.1]
  have k : 10≤s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have a : s≤y := Real.sqrt_le_sqrt (by nlinarith [location.1])
  have b : y≤2*s := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow,show y^2=τ*p from Real.sq_sqrt (by positivity),
      show s^2=(p:ℝ) from Real.sq_sqrt (by positivity)]
    nlinarith [location.2.1]
  have c : (j:ℝ)≤y+1/2 := Nat.floor_le (by linarith)
  have d : y+1/2<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have e : |(j:ℝ)-y|≤1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f₁ : 5≤(j:ℝ) := by linarith
  refine ⟨by exact_mod_cast f₁,by change (j:ℝ)≤4*s;linarith,e,?_⟩
  have m : |(j:ℝ)^2-y^2|≤3*s := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0≤(j:ℝ)+y by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right e (by linarith : 0≤(j:ℝ)+y)]
  have r : 0<(p:ℝ) := by linarith
  have v : 0<s := by linarith
  change |(j:ℝ)^2/p-τ|≤3/s
  rw [show (j:ℝ)^2/p-τ=((j:ℝ)^2-y^2)/p by
      rw [show y^2=τ*p from Real.sq_sqrt (by positivity)];field_simp,
    abs_div,abs_of_pos r]
  apply (div_le_div_of_nonneg_right m r.le).trans_eq
  field_simp
  rw [show s^2=(p:ℝ) from Real.sq_sqrt r.le]
theorem lower (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) (h : 100≤p) :
    4/27-K/Real.sqrt p≤P p (candidate p) := by
  have u := sample p h
  have e := abs_le.mp (CompactLaw.original p _ hp odd u.1 4 u.2.1).1
  have t : 0≤τ := by linarith [location.1]
  have v := regular (ratio p (candidate p)) τ (by unfold ratio;positivity) t
  rw [peak.1] at v
  have j := abs_le.mp (v.trans (mul_le_mul_of_nonneg_left u.2.2.2 (by norm_num)))
  rw [K,add_div]
  simp only [div_eq_mul_inv] at e j ⊢
  linarith
end Nearest
end
section
-- Winner
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest
namespace Winner
def best (p : ℕ) [NeZero p] (n : ℕ) := 5≤n ∧ ∀ j : ℕ, 5≤j → P p j≤P p n
theorem outside (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (hn : 4*Real.sqrt p<(n:ℝ)) :
    P p n≤1/9+budget 4/Real.sqrt p := by
  have a : 10≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num;exact_mod_cast h)
  have u : 7≤⌊4*Real.sqrt p⌋₊ := Nat.le_floor (by push_cast;linarith)
  have v := ((Nat.floor_lt (by positivity)).mpr hn).le
  apply (OuterLaw.original p n hp odd (le_trans u v) 4 (by norm_num) (by omega) v).trans
  have e := Real.add_one_le_exp (4^2/2)
  have k : decay (4^2/2)≤1/9 := by
    rw [decay,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact add_le_add_left k _
theorem ceiling (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (hn : 5≤n) :
    P p n≤4/27+budget 4/Real.sqrt p := by
  rcases le_or_gt (n:ℝ) (4*Real.sqrt p) with a|a
  · have k := (abs_le.mp (CompactLaw.original _ _ hp odd hn 4 a).1).2
    linarith [(PeakShape.unique (ratio p n)).1]
  · linarith [outside p n hp odd h a]
theorem maximum (p : ℕ) [NeZero p] (n : ℕ) (hp : Residues.prime p)
    (odd : p%2=1) (h : 100≤p) (w : best p n) :
    |P p n-4/27|≤K/Real.sqrt p := by
  have a := (lower p hp odd h).trans (w.2 _ (sample _ h).1)
  have u := ceiling p n hp odd h w.1
  have b : budget 4/Real.sqrt p≤K/Real.sqrt p :=
    div_le_div_of_nonneg_right (by unfold K;linarith) (by positivity)
  rw [abs_le]
  constructor <;> linarith
theorem cutoff (p n : ℕ → ℕ) [∀ i, NeZero (p i)] (hp : ∀ i, Residues.prime (p i))
    (odd : ∀ i, p i%2=1) (h : Tendsto p atTop atTop)
    (w : ∀ᶠ i in atTop, best (p i) (n i)) :
    ∀ᶠ i in atTop, (n i:ℝ)≤4*Real.sqrt (p i) := by
  have r := (Regimes.vanishing p h (K+budget 4)).eventually_lt_const (by norm_num : (0:ℝ)<1/27)
  filter_upwards [h.eventually (eventually_ge_atTop 100),r,w] with i hi hr hw
  by_contra he
  have a := outside _ _ (hp i) (odd i) hi (lt_of_not_ge he)
  have b := (abs_le.mp (maximum _ _ (hp i) (odd i) hi hw)).1
  rw [add_div] at hr
  linarith
end Winner
end
section
-- PeakLimit
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest Winner
namespace PeakLimit
theorem inverse (t : ℕ → ℝ) (h : Tendsto (fun i => f (t i)) atTop (𝓝 (4/27))) :
    Tendsto t atTop (𝓝 τ) := by
  have m : Tendsto (fun i => Real.sqrt (3*(4/27-f (t i)))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,Real.sqrt_zero] using
      (((tendsto_const_nhds (x:=(4/27:ℝ))).sub h).const_mul 3).sqrt
  have v : Tendsto (fun i => z (t i)) atTop (𝓝 (z τ)) := by
    rw [location.2.2]
    exact ScaledLaw.approach _ _ _ m (Eventually.of_forall (fun i => (PeakShape.unique _).2.2))
  have j := (v.log (Real.exp_pos _).ne').const_mul (-3)
  have e (x : ℝ) : -3*Real.log (z x)=x := by unfold z;rw [Real.log_exp];ring
  simpa only [e] using j
theorem scale (p n : ℕ) : Real.sqrt (ratio p n)=(n:ℝ)/Real.sqrt p := by
  rw [ratio,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
variable (p n : ℕ → ℕ) [∀ i, NeZero (p i)]
theorem original (hp : ∀ i, Residues.prime (p i)) (odd : ∀ i, p i%2=1)
    (h : Tendsto p atTop atTop) (w : ∀ᶠ i in atTop, best (p i) (n i)) :
    Tendsto (fun i => P (p i) (n i)) atTop (𝓝 (4/27)) ∧
    Tendsto (fun i => (n i:ℝ)/Real.sqrt (p i)) atTop (𝓝 (Real.sqrt τ)) ∧
    Tendsto (fun i => Q (p i) (n i)) atTop (𝓝 (19/27)) ∧
    (∀ᶠ i in atTop, 0<(b (n i):ℝ)*(R (p i) (n i):ℝ)) ∧
    Tendsto (fun i => (O (p i) (n i):ℝ)/((b (n i):ℝ)*(R (p i) (n i):ℝ))) atTop (𝓝 (4/19)) := by
  have wp := w.mono fun _ hi => hi.1
  have a : Tendsto (fun i => P (p i) (n i)) atTop (𝓝 (4/27)) := by
    apply ScaledLaw.approach _ _ _ (Regimes.vanishing _ h K)
    filter_upwards [h.eventually (eventually_ge_atTop 100),w] with i he hu
    exact maximum _ _ (hp i) (odd i) he hu
  have t : Tendsto (fun i => ratio (p i) (n i)) atTop (𝓝 τ) := by
    apply inverse
    apply Regimes.lift _ _ _ _ a (Regimes.vanishing _ h (budget 4))
    filter_upwards [wp,cutoff p n hp odd h w] with i he hu
    rw [abs_sub_comm]
    exact (CompactLaw.original _ _ (hp i) (odd i) he 4 hu).1
  have q := (Regimes.finite p n hp odd h wp τ (by linarith [location.1]) t).2
  rw [peak.2] at q
  have pos : 0<(19/27:ℝ) := by norm_num
  refine ⟨a,by simpa only [scale] using t.sqrt,q,?_,?_⟩
  · filter_upwards [wp,q.eventually_ne pos.ne'] with i he hu
    have r : 0<(R (p i) (n i):ℝ) := by
      have b₁ : 0≤(R (p i) (n i):ℝ) := by unfold R;positivity
      apply b₁.lt_of_ne
      intro e
      simp [Q,←e] at hu
    have b₁ : 0<(b (n i):ℝ) := by exact_mod_cast (BitError.positive (n i) (by omega)).1
    exact mul_pos b₁ r
  · have v := a.div q pos.ne'
    rw [show (4/27:ℝ)/(19/27)=4/19 by norm_num] at v
    apply v.congr'
    filter_upwards [wp] with i he
    have y := (PrimeMass.size _ _ (hp i) (odd i) he).1
    exact SparseLaw.conditional _ _ (by exact_mod_cast y.ne')
end PeakLimit
end
section
-- PeakLaw
open Strata RawMass BitMass BitCost Diagonals FiniteAvg MeanValue PrimeMass
open scoped Classical
open Shape Filter Topology
open PeakShape CompactLaw
open Nearest Winner
namespace PeakLaw
theorem attain (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) :
    ∃ n, best p n := by
  have finite (k : ℕ) : ∃ n, 5≤n ∧ ∀ j, 5≤j → j≤5+k → P p j≤P p n := by
    induction k with
    | zero =>
      refine ⟨5,le_rfl,?_⟩
      intro j h hj
      rw [show j=5 by omega]
    | succ k ih =>
      obtain ⟨n,u,w⟩ := ih
      rcases le_total (P p n) (P p (5+k.succ)) with b|b
      · refine ⟨5+k.succ,by omega,?_⟩
        intro j h hj
        rcases hj.eq_or_lt with e|e
        · rw [e]
        · exact (w j h (by omega)).trans b
      · refine ⟨n,u,?_⟩
        intro j h hj
        rcases hj.eq_or_lt with e|e
        · rwa [e]
        · exact w j h (by omega)
  obtain ⟨n,u,w⟩ := finite (3*p^2)
  refine ⟨n,u,?_⟩
  intro j h
  by_cases a : j≤5+3*p^2
  · exact w j h a
  have v : 3*((p:ℤ)^2-1)<2*(j:ℤ) := by
    have t : (5:ℤ)+3*(p:ℤ)^2<j := by exact_mod_cast lt_of_not_ge a
    omega
  have z : P p j=0 := by rw [P,LengthBound.vanish p j hp odd h v];simp
  rw [z]
  exact (probabilities p n hp odd u).1
theorem original (p : ℕ) [NeZero p] (hp : Residues.prime p) (odd : p%2=1) :
    (∃ n, best p n) ∧
    (100≤p → ∀ n, best p n → |P p n-4/27|≤K/Real.sqrt p) := by
  exact ⟨attain p hp odd,fun h n w => maximum p n hp odd h w⟩
end PeakLaw
end
section
-- CheckInputs
namespace CheckInputs
def binaryRows : List (Nat × Int × Int × Int) := [
    (7, 21, 385, 406),
    (8, 43, 1104, 1232),
    (9, 85, 2997, 3186),
    (10, 171, 7800, 8340),
    (11, 341, 19657, 20702),
    (12, 683, 48360, 50808),
    (13, 1365, 116597, 121706),
    (14, 2731, 276640, 287868),
    (15, 5461, 647385, 671190),
    (16, 10923, 1497632, 1548704),
    (17, 21845, 3430005, 3538210)]
def oddRows : List (Nat × Nat × Int × List Int × Int) := [
    (3, 7, 182, [122, 140, 140, 122], 60),
    (3, 8, 547, [364, 427, 400, 427, 364], 183),
    (3, 9, 1640, [1094, 1274, 1220, 1220, 1274, 1094], 546),
    (3, 10, 4921, [3280, 3829, 3640, 3721, 3640, 3829, 3280], 1641),
    (3, 11, 14762, [9842, 11480, 10940, 11102, 11102, 10940, 11480, 9842], 4920),
    (3, 12, 44287, [29524, 34447, 32800, 33367, 33124, 33367, 32800, 34447, 29524], 14763),
    (5, 7, 1302, [546, 676, 676, 546], 260),
    (5, 8, 6573, [2604, 3549, 2704, 3549, 2604], 1365),
    (5, 9, 32552, [13146, 16926, 14196, 14196, 16926, 13146], 6510),
    (5, 10, 163073, [65104, 85449, 67704, 74529, 67704, 85449, 65104], 32865),
    (7, 7, 4902, [1466, 1900, 1900, 1466], 700),
    (7, 8, 34543, [9804, 13927, 10000, 13927, 9804], 5131),
    (7, 9, 240200, [69086, 93138, 73300, 73300, 93138, 69086], 34314),
    (11, 7, 29526, [5562, 7564, 7564, 5562], 2684),
    (11, 8, 325851, [59052, 86211, 59536, 86211, 59052], 30591),
    (13, 7, 57462, [9122, 12580, 12580, 9122], 4420)]
end CheckInputs
end
section
-- ListedColours
open Cuts Sieve Strata BitMass BitColour BitCost Diagonals
open Binary (I B)
open scoped Classical
namespace ListedColours
def proper : C → List C → Prop
  | _, [] => True
  | c, d::ds => c≠(0,0) ∧ d≠(0,0) ∧ c≠d ∧ proper d ds
def anchored (n : Nat) (z : List C) :=
  z.length=n ∧ proper blue z ∧ bot (lastFrame I z)=BitColour.red ∧ top (lastFrame I z)=blue
def mask (n : Nat) (z : List C) :=
  (testList n).filter (fun d =>
    decide (bot (lastFrame I (z.take d.1)) ≠ bot (lastFrame I (z.take d.2))))
def weight (n : Nat) (z : List C) : Int := ((2*(mask n z).length+r n (mask n z):Nat):Int)
theorem edges (P : B) (z : List C) : walks P z ↔ proper (top P) z := by
  induction z generalizing P with
  | nil => simp [walks,proper]
  | cons d ds ih => simp only [walks,proper,binary_edges,ih,appendV,top,and_assoc]
theorem signed (c d : C) : same c d ↔ c=d := by
  have h : Cuts.flip d=d := by
    have a : ∀ x : Fin 2, -x=x := by decide
    simp [Cuts.flip,a]
  simp [same,h]
theorem unique (z t : List C) : Cuts.equiv z t ↔ z=t := by
  induction z generalizing t with
  | nil => cases t <;> simp [Cuts.equiv]
  | cons x z ih => cases t <;> simp [Cuts.equiv,signed,ih]
theorem all (n : Nat) : (enumeration n).Nodup ∧
    ∀ z, z∈enumeration n ↔ anchored n z := by
  constructor
  · exact Strata.nodup_map _ _ (sol_nd 2 n) (fun u _ v _ e =>
      Anchors.injective I base u v ((unique _ _).mpr e))
  intro z
  rw [enumeration,List.mem_map]
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨e,h⟩ := (sol_mem _ _ _).mp m
    obtain ⟨⟨a,b,c⟩,d⟩ := Anchors.graph_walk I base w h
    exact ⟨d.trans e,(edges _ _).mp a,(signed _ _).mp c,(signed _ _).mp b⟩
  · rintro ⟨e,a,b,c⟩
    have g : closed I z := ⟨(edges I z).mpr a,(signed _ _).mpr c,(signed _ _).mpr b⟩
    obtain ⟨w,h,d,t,_⟩ := Anchors.onto I base z g
    exact ⟨w,(sol_mem _ _ _).mpr ⟨d.trans e,h⟩,(unique _ _).mp t⟩
theorem weights (n : Nat) :
    total (enumeration n) (weight n)=total (solutions 2 n) (fun w => (cost n w:Int)) := by
  unfold enumeration
  rw [show total _ _ = total (solutions 2 n) (fun w => weight n (Anchors.route I w)) from
    (by simp only [total,List.map_map,Function.comp_def] :
      total ((solutions 2 n).map (Anchors.route I)) (weight n)=_)]
  apply Labelled.eq_total
  intro w m
  obtain ⟨e,h⟩ := (sol_mem _ _ _).mp m
  have t : mask n (Anchors.route I w)=chosen n w := by
    apply List.filter_congr
    rintro ⟨i,j⟩ a
    apply Bool.eq_iff_iff.mpr
    rw [BitColour.read w h i j (by rw [e];exact (exact_tests n i j).mp a),decide_eq_true_iff]
    rfl
  rw [weight,t]
  rfl
end ListedColours
end
section
-- BinaryRows
open Sieve Strata BitMass BitPairs BitAverage BitCost ListedColours CheckInputs
namespace BinaryRows
def term (k : Nat) : Int := ((2:Int)^k+2*(-1)^k)/6
def productSum (n : Nat) := total (gapsOf n) (fun d => term d*term (n-d))
def verify (x : Nat × Int × Int × Int) : Bool :=
  let (n,c,w,L) := x
  let t := (n:Int)*(2*productSum n-term (n-3))
  decide (7≤n ∧ term n=c ∧ c*((n:Int)*((n-3:Nat):Int))-t=w ∧ 2*t=L)
theorem count (k : Nat) (hk : 1≤k) : b k=term k := by
  rw [term,←value k hk]
  omega
theorem sums (n : Nat) : convolution n=productSum n := by
  apply Labelled.eq_total
  intro d m
  obtain ⟨i,h,e⟩ := List.mem_range'.mp m
  rw [count d (by omega),count (n-d) (by omega)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem values : binaryRows.map Prod.fst=List.range' 7 11 ∧ binaryRows.all verify=true := by
  decide +kernel
theorem real_lead (n : Nat) (hn : 7≤n) :
    2*(b n:ℝ)*MeanValue.a n=(lead n:ℝ) := by
  have hb : (b n:ℝ)≠0 := by exact_mod_cast (BitError.positive n (by omega)).1.ne'
  unfold MeanValue.a lead
  push_cast
  field_simp
theorem original (n : Nat) (c w L : Int) (m : (n,c,w,L)∈binaryRows) :
    (enumeration n).Nodup ∧ (∀ z, z∈enumeration n ↔ anchored n z) ∧
    ((enumeration n).length:Int)=c ∧ total (enumeration n) (weight n)=w ∧
    lead n=L ∧ 2*(b n:ℝ)*MeanValue.a n=(L:ℝ) := by
  have a := List.all_eq_true.mp values.2 _ m
  simp only [verify,decide_eq_true_eq] at a
  obtain ⟨hn,e,u,v⟩ := a
  have h : b n=c := (count n (by omega)).trans e
  have g : lead n=L := by
    rw [lead,sums,count (n-3) (by omega),mul_assoc]
    exact v
  refine ⟨(ListedColours.all n).1,(ListedColours.all n).2,?_,?_,g,(real_lead n hn).trans (by rw [g])⟩
  · rw [enumeration,List.length_map]
    exact h
  rw [weights,BitCost.original n hn,sums,h,count (n-3) (by omega)]
  exact u
theorem octagon : 2*(b 8:ℝ)*MeanValue.a 8=1232 := by
  have h := (original 8 43 1104 1232 (by simp [binaryRows])).2.2.2.2.2
  exact h.trans (by norm_num)
end BinaryRows
end
section
-- WalkTotals
end
section
-- OddRows
open CheckInputs WalkTotals Farey Sample Strata
open scoped Classical
namespace OddRows
def expected := [(3,12),(5,10),(7,9),(11,8),(13,7)].flatMap
  (fun b : Nat × Nat => (List.range' 7 (b.2-6)).map (fun n => (b.1,n)))
def primeTest (p : Nat) := (List.range (p+1)).all (fun d => decide (d∣p → d=1 ∨ d=p))
def cuts (p n : Nat) :=
  (List.range' 2 (n-3)).map (fun d => evalT p (d+1)*evalT p (n-d+1))
def verify (x : Nat × Nat × Int × List Int × Int) : Bool :=
  let (p,n,t,v,r) := x
  decide (3≤p ∧ p%2=1 ∧ primeTest p=true ∧ 7≤n ∧ evalT p n=t ∧
    cuts p n=v ∧ (p:Int)*evalT p (n-2)=r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem values : oddRows.map (fun a => (a.1,a.2.1))=expected ∧ oddRows.length=16 ∧
    oddRows.all verify=true := by
  decide +kernel
theorem prime (p : Nat) (h : 3≤p) (t : primeTest p=true) : Residues.prime p := by
  refine ⟨by omega,?_⟩
  intro d a
  have m : d∈List.range (p+1) := List.mem_range.mpr (by have := Nat.le_of_dvd (by omega) a;omega)
  exact of_decide_eq_true (List.all_eq_true.mp t d m) a
theorem position (p n d : Nat) (hd : 2≤d) (h : d≤n-2) :
    (cuts p n)[d-2]?=some (evalT p (d+1)*evalT p (n-d+1)) := by
  rw [cuts,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range'];omega),
    List.getElem_range']
  simp [show 2+(d-2)=d by omega]
theorem original (p n : Nat) (t : Int) (v : List Int) (r : Int) (m : (p,n,t,v,r)∈oddRows) :
    Residues.prime p ∧ p%2=1 ∧ 7≤n ∧ v.length=n-3 ∧
    ∃ _nz : NeZero p, ∃ _inst : Lean.Grind.Field (Fin p),
      RawMass.usable (Fin p) ∧ RawMass.T p n=t ∧
      population (List.finRange p) n=solutions p n ∧ (population (List.finRange p) n).Nodup ∧
      ∀ x : Frame (Fin p), ∀ i, i<n →
        (number (List.finRange p) n (Y x i)=r ∧ r=(p:Int)*RawMass.T p (n-2)) ∧
        (∀ j, Frieze.diagonal n i j → number (List.finRange p) n (E x i (j-i))=
          number (List.finRange p) n (fun w => Arcs.flag w (i,j))) ∧
        ∀ d, 2≤d → d≤n-2 →
          v[d-2]?=some (number (List.finRange p) n (E x i d)) ∧
          number (List.finRange p) n (E x i d)=RawMass.T p (d+1)*RawMass.T p (n-d+1) := by
  have a := List.all_eq_true.mp values.2.2 _ m
  simp only [verify,decide_eq_true_eq] at a
  obtain ⟨hp,ho,ht,hn,htot,hv,hr⟩ := a
  have pr := prime p hp ht
  let _ : NeZero p := ⟨by omega⟩
  let _ : Inv (Fin p) := ⟨Residues.inv pr⟩
  let _ : Div (Fin p) := ⟨fun x y => x*Residues.inv pr y⟩
  let _ : HPow (Fin p) Int (Fin p) := ⟨Residues.power pr⟩
  let _ : Lean.Grind.Field (Fin p) := Lean.Grind.Field.mk (fun _ _ => rfl) (Residues.nontrivial pr)
    (show Residues.inv pr 0 = 0 by simp [Residues.inv]) (fun {a} e => Residues.cancel pr a e)
    (fun a => Lean.Grind.Semiring.pow_zero a) (fun a n => Lean.Grind.Semiring.pow_succ a n) (Residues.neg_power pr)
  have odd : (2:Fin p)≠0 := by
    intro e
    have a := congrArg Fin.val e
    change 2%p=0 at a
    have := pr.1
    rw [Nat.mod_eq_of_lt (by omega)] at a
    omega
  let l := List.finRange p
  have nd := List.nodup_finRange p
  have full : ∀ z, z∈l := List.mem_finRange
  have pe (k : Nat) : population l k=solutions p k := by
    unfold population solutions l
    rw [RawMass.alphabet]
  have eq (k : Nat) : RawMass.T p k=Totals.count l k := by
    rw [←(sample l nd full k).2.1,pe]
    rfl
  have et (k : Nat) (h : 2≤k) : Totals.count l k=evalT p k := by
    rw [WalkTotals.count _ nd full odd k h,show l.length=p from List.length_finRange]
  refine ⟨pr,ho,hn,by simp [←hv,cuts],inferInstance,inferInstance,odd,(eq n).trans ((et n (by omega)).trans htot),
    pe n,(sample l nd full n).1,?_⟩
  intro x i hi
  constructor
  · rw [returns l nd full odd x i n hi (by omega),eq,et _ (by omega),←hr,List.length_finRange]
    exact ⟨rfl,rfl⟩
  constructor
  · intro j hj
    have hd := hj
    unfold Frieze.diagonal at hj
    apply SlotRate.congruent
    intro w len _
    rw [←Replace.from_word x (i,j) w (by rw [len];exact hd)]
    simp only [Reading.ordinary,Orbit.link,Orbit.vertex,Segment.gate,E,len,
      Nat.mod_eq_of_lt (show i<n by omega),Nat.mod_eq_of_lt (show j<n by omega),
      show i+(j-i)=j by omega]
    rfl
  intro d h1 h2
  have cut := single l nd full odd x i d (n-d) (by omega) h1 (by omega)
  rw [show d+(n-d)=n by omega] at cut
  rw [cut,eq,eq,←hv,position p n d h1 h2,et _ (by omega),et _ (by omega)]
  exact ⟨rfl,rfl⟩
end OddRows
end
section
-- SectionSix
open Sieve Strata Farey Sample CheckInputs ListedColours
open scoped Classical
namespace SectionSix
theorem walk_list {K : Type} [Lean.Grind.Field K] (l : List K)
    (nd : l.Nodup) (full : ∀ t, t∈l) (x : Frame K) (n : Nat) :
    (∀ w∈population l n, ∃ z, Cuts.follows (Totals.mat x) w z ∧ Cuts.closed (Totals.mat x) z ∧
      z.length=n ∧ ∀ t, Cuts.follows (Totals.mat x) w t ↔ Cuts.equiv z t) ∧
    (∀ z, Cuts.closed (Totals.mat x) z → z.length=n →
      ∃ w∈population l n, Cuts.follows (Totals.mat x) w z ∧
        (∀ v, Cuts.follows (Totals.mat x) v z → w=v) ∧
        ∀ i (h : i<z.length), Cuts.same (Around.visit x w (i+1)).x z[i]) ∧
    (∀ i, i<n → 7≤n →
      number l n (Y x i)=number l n (Orbit.link x true i (i+2))) := by
  have a := WalkSample.original l nd full x n
  refine ⟨a.1,a.2.1,?_⟩
  · intro i hi hn
    apply SlotRate.congruent
    intro w len sol
    exact Orbit.read x true i 2 w sol (by omega)
theorem original :
    binaryRows.map Prod.fst=List.range' 7 11 ∧
    (∀ n c w L, (n,c,w,L)∈binaryRows →
      (enumeration n).Nodup ∧ (∀ z, z∈enumeration n ↔ anchored n z) ∧
      ((enumeration n).length:Int)=c ∧ total (enumeration n) (weight n)=w ∧
      BitCost.lead n=L ∧ 2*(BitMass.b n:ℝ)*MeanValue.a n=(L:ℝ)) ∧
    2*(BitMass.b 8:ℝ)*MeanValue.a 8=1232 ∧
    oddRows.map (fun a => (a.1,a.2.1))=OddRows.expected ∧ oddRows.length=16 ∧
    ∀ p n t v r, (p,n,t,v,r)∈oddRows →
      Residues.prime p ∧ p%2=1 ∧ 7≤n ∧ v.length=n-3 ∧
      ∃ _nz : NeZero p, ∃ _inst : Lean.Grind.Field (Fin p),
        RawMass.usable (Fin p) ∧ RawMass.T p n=t ∧
        population (List.finRange p) n=solutions p n ∧ (population (List.finRange p) n).Nodup ∧
        ∀ x : Frame (Fin p), ∀ i, i<n →
          (number (List.finRange p) n (Orbit.link x true i (i+2))=r ∧ r=(p:Int)*RawMass.T p (n-2)) ∧
          ∀ j, Frieze.diagonal n i j →
            let u := number (List.finRange p) n (fun w => Arcs.flag w (i,j))
            v[j-i-2]?=some u ∧ u=RawMass.T p (j-i+1)*RawMass.T p (n-(j-i)+1) := by
  refine ⟨BinaryRows.values.1,BinaryRows.original,BinaryRows.octagon,
    OddRows.values.1,OddRows.values.2.1,?_⟩
  intro p n t v r m
  obtain ⟨a,b,c,d,nz,inst,odd,h,e,f,g⟩ := OddRows.original p n t v r m
  refine ⟨a,b,c,d,nz,inst,odd,h,e,f,?_⟩
  intro x i hi
  have q := walk_list _ (List.nodup_finRange p) List.mem_finRange x n
  obtain ⟨u,a0,k⟩ := g x i hi
  refine ⟨?_,?_⟩
  · rw [←q.2.2 i hi c]
    exact u
  intro j hj
  dsimp only
  rw [←a0 j hj]
  unfold Frieze.diagonal at hj
  exact k (j-i) (by omega) (by omega)
end SectionSix
end
