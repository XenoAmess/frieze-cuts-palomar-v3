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
