module
public import WordCounts
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public section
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
