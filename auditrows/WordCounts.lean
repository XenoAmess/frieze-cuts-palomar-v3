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
theorem det (w : List R) : (M w).a*(M w).d - (M w).b*(M w).c = 1 := by
  induction w with
  | nil => simp only [M, scalar]; grind
  | cons x t ih => simp only [M, mul, step]; grind
theorem assoc (P Q T : Mat R) : mul (mul P Q) T = mul P (mul Q T) := by
  simp only [mul, Mat.mk.injEq]
  grind
theorem concat (l r : List R) : M (l ++ r) = mul (M r) (M l) := by
  induction l with
  | nil => simp only [List.nil_append, M, scalar, mul]; cases M r; congr 1 <;> grind
  | cons x xs ih => simp only [List.cons_append, M, ih, assoc]
theorem one (x : R) : M [x] = step x := by
  simp only [M, mul, scalar, step, Mat.mk.injEq]
  grind
theorem recur (w : List R) (x y : R) :
    K (w ++ [x,y]) = y*K (w ++ [x]) - K w := by
  rw [show w ++ [x,y] = (w ++ [x]) ++ [y] by simp]
  simp only [K, concat, one, mul, step]
  grind
theorem cap (b : List R) :
    (∃ x y : R, solution (x :: (b ++ [y]))) ↔ sign (K b) := by
  have h := det b
  have calcM (x y : R) : M (x :: (b ++ [y])) = mul (mul (step y) (M b)) (step x) := by
    rw [M, concat, one]
  simp only [solution, calcM, mul, step, scalar, Mat.mk.injEq, K, sign]
  constructor
  · rintro ⟨x,y,s,hs,_,_,_,hd⟩
    grind
  · intro hs
    refine ⟨-((M b).a * (M b).b), (M b).a * (M b).c, -(M b).a, ?_⟩
    rcases hs with h1 | h1 <;> rw [h1] at h ⊢ <;> grind
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
omit [CommRing R] in
theorem turn_length (w : List R) (rev : Bool) (k : Nat) :
    (turn w rev k).length = w.length := by
  cases rev <;> simp [turn] <;> omega
private theorem frame {α : Type} (t : List α) (ht : 3 ≤ t.length) :
    ∃ u a v, t = u :: (a ++ [v]) ∧ a ≠ [] := by
  match t with
  | [] => simp at ht
  | u :: l =>
    have h := List.reverse_reverse l
    generalize l.reverse = r at h
    cases r with
    | nil => simp at h; rw [h] at ht; simp at ht
    | cons v z =>
      simp only [List.reverse_cons] at h
      refine ⟨u, z.reverse, v, by rw [h], List.length_pos_iff.mp ?_⟩
      rw [← h] at ht
      simp only [List.length_cons, List.length_append, List.length_nil] at ht
      omega
theorem split_iff (w : List R) :
    reducible w ↔ ∃ rev k r, cut w rev k r := by
  constructor
  · rintro ⟨rev,k,a,b,u,v,x,y,ha,hb,he,hs⟩
    have L := turn_length w rev k
    rw [he] at L
    simp only [List.length_cons, List.length_append] at L
    refine ⟨rev,k,b.length,?_,?_,?_⟩
    · have : 0 < b.length := List.length_pos_iff.mpr hb
      omega
    · have : 0 < a.length := List.length_pos_iff.mpr ha
      omega
    · rw [he, show w.length-b.length = a.length+2 by omega]
      rw [List.drop_succ_cons, ← List.drop_drop, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_length, List.nil_append, List.drop_succ_cons, List.drop_zero]
      exact (cap b).mp ⟨x,y,hs⟩
  · rintro ⟨rev,k,r,hr,hl,hs⟩
    generalize he : turn w rev k = l at *
    have L := turn_length w rev k
    rw [he] at L
    let b := l.drop (w.length-r)
    let t := l.take (w.length-r)
    have hb : b ≠ [] := by
      apply List.length_pos_iff.mp
      simp only [b, List.length_drop]; omega
    obtain ⟨x,y,hxy⟩ := (cap b).mpr hs
    have ht : 3 ≤ t.length := by simp only [t, List.length_take]; omega
    have eq : l = t ++ b := (List.take_append_drop _ _).symm
    obtain ⟨u,a,v,h,ha⟩ := frame t ht
    refine ⟨rev,k,a,b,u-y,v-x,x,y,ha,hb,?_,hxy⟩
    rw [he,eq,h]
    simp only [List.cons_append,List.append_assoc,List.nil_append]
    congr 1
    · grind
    · congr 2 <;> grind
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
theorem cast_matrix (m : Nat) [NeZero m] (w : List Int) :
    M (red m w) = liftMat m (M w) := by
  induction w with
  | nil => simp [red,M,liftMat,scalar,Ring.intCast_zero,Ring.intCast_one]
  | cons x l ih =>
    change mul (M (red m l)) (step (IntCast.intCast x : Fin m)) = _
    rw [ih]
    simp only [M,mul,step,liftMat, Ring.intCast_mul, Ring.intCast_add,
      Ring.intCast_neg, Ring.intCast_zero, Ring.intCast_one]
theorem cast_iff (m : Nat) [NeZero m] (x y : Int) :
    (IntCast.intCast x : Fin m) = (IntCast.intCast y : Fin m) ↔ (m : Int) ∣ x-y := by
  have hm : (m : Int) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have h := Int.emod_nonneg x hm
  have k := Int.emod_nonneg y hm
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · intro he
    have a := congrArg Fin.val he
    rw [Fin.val_intCast, Fin.val_intCast] at a
    omega
  · intro he
    apply Fin.ext
    rw [Fin.val_intCast, Fin.val_intCast, he]
theorem crt (odd : p % 2 = 1) (x y : Int) :
    (IntCast.intCast x : Fin (2*p)) = (IntCast.intCast y : Fin (2*p)) ↔
    (IntCast.intCast x : Fin 2) = (IntCast.intCast y : Fin 2) ∧ (IntCast.intCast x : Fin p) = (IntCast.intCast y : Fin p) := by
  have hc : Nat.Coprime 2 p := by
    change Nat.gcd 2 p = 1
    rw [Nat.gcd_rec,odd]
    decide
  rw [cast_iff,cast_iff,cast_iff, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs (a := (2 : Nat)),
    ← Int.natAbs_dvd_natAbs (a := (p : Int))]
  simp only [Int.natAbs_natCast]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) h⟩, fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
omit [NeZero p] in
theorem crt_surj (odd : p % 2 = 1) (u : Fin 2) (v : Fin p) :
    ∃ z : Nat, z < 2*p ∧ z % 2 = u.val ∧ z % p = v.val := by
  by_cases h : v.val % 2 = u.val
  · exact ⟨v.val, by omega,h,Nat.mod_eq_of_lt v.isLt⟩
  · refine ⟨v.val+p, by omega, by omega, ?_⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
theorem crt_sign (odd : p % 2 = 1) (x : Int) :
    sign (IntCast.intCast x : Fin (2*p)) ↔ sign (IntCast.intCast x : Fin 2) ∧ sign (IntCast.intCast x : Fin p) := by
  have a := crt odd x 1
  have b := crt odd x (-1)
  simp only [Ring.intCast_neg, Ring.intCast_one] at a b
  unfold sign
  rw [a, b, show (-1 : Fin 2) = 1 by decide]
  grind
private theorem fixed_sign (odd : p % 2 = 1) (w : List Int) (s : Int) :
    M (red (2*p) w) = scalar (IntCast.intCast s : Fin (2*p)) ↔
    M (red 2 w) = scalar (IntCast.intCast s : Fin 2) ∧ M (red p w) = scalar (IntCast.intCast s : Fin p) := by
  have a := crt odd (M w).b 0
  have b := crt odd (M w).c 0
  simp only [Ring.intCast_zero] at a b
  simp only [cast_matrix, liftMat, scalar, Mat.mk.injEq, crt odd, a, b]
  grind
theorem crt_solution (odd : p % 2 = 1) (w : List Int) :
    solution (red (2*p) w) ↔ solution (red 2 w) ∧ solution (red p w) := by
  have h {R : Type} [CommRing R] (l : List R) :
      solution l ↔ M l = scalar 1 ∨ M l = scalar (-1) := by
    constructor
    · rintro ⟨s,hs,he⟩
      unfold sign at hs
      grind
    · rintro (e|e)
      · exact ⟨1,Or.inl rfl,e⟩
      · exact ⟨-1,Or.inr rfl,e⟩
  have a := fixed_sign odd w 1
  have b := fixed_sign odd w (-1)
  simp only [Ring.intCast_neg, Ring.intCast_one] at a b
  rw [h, h, h, a, b, show (-1 : Fin 2) = 1 by decide]
  grind
theorem red_drop (m : Nat) [NeZero m] (w : List Int) (rev : Bool) (k r : Nat) :
    (turn (red m w) rev k).drop ((red m w).length-r) =
      red m ((turn w rev k).drop (w.length-r)) := by
  cases rev <;> simp [turn,red,List.map_drop,List.map_take]
theorem crt_cut (odd : p % 2 = 1) (w : List Int) (rev : Bool) (k r : Nat) :
    cut (red (2*p) w) rev k r ↔ cut (red 2 w) rev k r ∧ cut (red p w) rev k r := by
  simp only [cut,red_drop,K,cast_matrix,liftMat,crt_sign odd]
  simp only [red, List.length_map]
  grind
theorem simultaneous (odd : p % 2 = 1) (w : List Int) :
    reducible (red (2*p) w) ↔
      ∃ rev k r, cut (red 2 w) rev k r ∧ cut (red p w) rev k r := by
  simp only [split_iff, crt_cut odd]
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
theorem recover (P : Mat R) (z : R × R) (h : oriented P) (hz : cross (top P) z = 1) :
    top (mul (step (cross (bot P) z)) P) = z ∧
    ∀ x, top (mul (step x) P) = z → x = cross (bot P) z := by
  simp only [oriented,cross,bot,top,mul,step] at *
  cases z
  simp only [Prod.mk.injEq] at *
  grind
theorem path_entry (w : List R) (P : Mat R) (h : oriented P) :
    cross (bot P) (top (mul (M w) P)) = K w := by
  simp only [oriented,cross,bot,top,mul,K] at *
  grind
theorem path_twist (w : List R) (P : Mat R) (s : R) (h : oriented P) :
    mul (M w) P = mul (scalar s) P ↔ M w = scalar s := by
  constructor
  · intro he
    have right : mul P (⟨-P.d,P.b,P.c,-P.a⟩ : Mat R) = scalar 1 := by
      simp only [oriented, cross, bot, top, mul, scalar, Mat.mk.injEq] at *
      grind
    have idR (T : Mat R) : mul T (scalar 1) = T := by
      cases T
      simp only [mul,scalar,Mat.mk.injEq]; grind
    have f := congrArg (fun T => mul T (⟨-P.d,P.b,P.c,-P.a⟩ : Mat R)) he
    simp only [assoc,right,idR] at f
    exact f
  · intro he; rw [he]
theorem common (x y z : R × R) (t : R) (h : cross x y * t = 1)
    (a b : R) :
    cross x z = a ∧ cross y z = b ↔
      z = ((a*y.1-b*x.1)*t,(a*y.2-b*x.2)*t) := by
  cases z
  simp only [cross, Prod.mk.injEq] at *
  constructor
  · rintro ⟨rfl,rfl⟩; grind
  · rintro ⟨rfl,rfl⟩; grind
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
theorem following (P : Mat R) (w : List R) : ∃ zs, follows P w zs := by
  induction w generalizing P with
  | nil => exact ⟨[],trivial⟩
  | cons x xs ih =>
    obtain ⟨zs,h⟩ := ih (nextFrame P x)
    exact ⟨top (nextFrame P x)::zs,Or.inl rfl,h⟩
theorem next_ok (P : Mat R) (h : oriented P) (x : R) :
    oriented (nextFrame P x) := by
  simp only [oriented,cross,top,bot,nextFrame,mul,step] at *
  grind
theorem next_bot (P : Mat R) (x : R) : bot (nextFrame P x) = top P := by
  simp only [bot,top,nextFrame,mul,step,Prod.mk.injEq]
  grind
theorem run_ok (P : Mat R) (h : oriented P) (w : List R) :
    oriented (mul (M w) P) := by
  induction w generalizing P with
  | nil => simp only [M,scalar,mul,oriented,cross,bot,top] at *; grind
  | cons x xs ih =>
    rw [M,assoc]
    exact ih _ (next_ok P h x)
theorem signed_edge (v w z : R × R) (e : same v w) :
    sign (cross v z) ↔ sign (cross w z) := by
  unfold same at e
  rcases e with rfl | rfl <;> simp only [sign, cross,flip] <;> grind
theorem lift_one (P : Mat R) (h : oriented P) (z : R × R) (e : sign (cross (top P) z)) :
    ∃ x, same (top (nextFrame P x)) z := by
  rcases e with he | he
  · exact ⟨_, Or.inl (recover P z h he).1⟩
  · have eq : cross (top P) (flip z) = 1 := by
      simp only [cross,flip] at *; grind
    exact ⟨_, Or.inr (recover P (flip z) h eq).1⟩
theorem decode (P Q : Mat R) (h : oriented P) (a : agrees P Q)
    (zs : List (R × R)) (e : walks Q zs) : ∃ w, follows P w zs := by
  induction zs generalizing P Q with
  | nil => exact ⟨[],trivial⟩
  | cons z zs ih =>
    rw [walks] at e
    obtain ⟨x,hx⟩ := lift_one P h z ((signed_edge _ _ _ a.1).mpr e.1)
    have aa : agrees (nextFrame P x) (appendV Q z) := by
      refine ⟨?_,?_⟩
      · exact hx
      · rw [next_bot]; exact a.1
    obtain ⟨w,hw⟩ := ih _ _ (next_ok P h x) aa e.2
    exact ⟨x::w,hx,hw⟩
theorem unique_step (P : Mat R) (h : oriented P) (x y : R) (z : R × R)
    (hx : same (top (nextFrame P x)) z) (hy : same (top (nextFrame P y)) z) :
    x = y := by
  have orientedZ (t : R) : cross (top P) (top (nextFrame P t)) = 1 := by
    have e := next_ok P h t
    unfold oriented at e; rw [next_bot] at e; exact e
  have u := orientedZ x
  have v := orientedZ y
  refine Eq.trans ((recover P _ h v).2 x ?_) ((recover P _ h v).2 y rfl).symm
  change top (nextFrame P x) = top (nextFrame P y)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at u ⊢ <;> rw [hy] at v ⊢
  all_goals cases z <;> simp only [cross, flip, Prod.mk.injEq] at * <;> grind
theorem unique_word (P : Mat R) (h : oriented P) (zs : List (R × R))
    (u v : List R) (hu : follows P u zs) (hv : follows P v zs) : u=v := by
  induction zs generalizing P u v with
  | nil => cases u <;> cases v <;> simp_all [follows]
  | cons z zs ih =>
    cases u with
    | nil => simp [follows] at hu
    | cons x xs =>
      cases v with
      | nil => simp [follows] at hv
      | cons y ys =>
        rw [follows] at hu hv
        have eq := unique_step P h x y z hu.1 hv.1
        subst y
        rw [ih _ (next_ok P h x) xs ys hu.2 hv.2]
theorem follow_data (P Q : Mat R) (h : oriented P) (a : agrees P Q)
    (w : List R) (zs : List (R × R)) (f : follows P w zs) :
    walks Q zs ∧ w.length = zs.length ∧ agrees (mul (M w) P) (lastFrame Q zs) := by
  induction w generalizing P Q zs with
  | nil =>
    cases zs with
    | nil =>
      have u : mul (M ([] : List R)) P = P := by
        cases P; simp only [M,scalar,mul,Mat.mk.injEq]; grind
      rw [u]; exact ⟨trivial,rfl,a⟩
    | cons => simp [follows] at f
  | cons x xs ih =>
    cases zs with
    | nil => simp [follows] at f
    | cons z zs =>
      rw [follows] at f
      have aa : agrees (nextFrame P x) (appendV Q z) := by
        refine ⟨?_,?_⟩
        · exact f.1
        · rw [next_bot]; exact a.1
      obtain ⟨hw,hl,he⟩ := ih _ _ (next_ok P h x) aa zs f.2
      have hz := next_ok P h x
      unfold oriented at hz
      rw [next_bot] at hz
      rw [M,assoc]
      refine ⟨⟨(signed_edge _ _ _ a.1).mp ?_,hw⟩,by simp [hl],he⟩
      rcases f.1 with h1|h1 <;> rw [h1] at hz <;> simp only [sign,cross,flip] at * <;> grind
theorem agree_transfer (P Q S : Mat R) (a : agrees P Q) :
    agrees P S ↔ agrees Q S := by
  simp only [agrees,same,top,bot,flip,Prod.mk.injEq] at *
  grind
theorem twist_iff (P T : Mat R) (h : oriented P) (k : oriented T) :
    agrees T P ↔ ∃ s, sign s ∧ T = mul (scalar s) P := by
  cases P; cases T
  simp only [agrees,oriented,cross,top,bot,same,flip,Prod.mk.injEq,sign,mul,scalar,Mat.mk.injEq] at *
  constructor
  · intro g
    by_cases hz : (1:R) = -1
    · refine ⟨1,Or.inl rfl,?_⟩
      grind
    · rcases g with ⟨g1|g1,g2|g2⟩
      · refine ⟨1,Or.inl rfl,?_⟩; grind
      · grind
      · grind
      · refine ⟨-1,Or.inr rfl,?_⟩; grind
  · rintro ⟨s,rfl|rfl,he⟩ <;> grind
theorem closed_iff (P : Mat R) (h : oriented P) (w : List R)
    (zs : List (R × R)) (f : follows P w zs) :
    closed P zs ↔ solution w := by
  have d := follow_data P P h ⟨Or.inl rfl,Or.inl rfl⟩ w zs f
  unfold closed solution
  rw [← agree_transfer _ _ _ d.2.2, twist_iff _ _ h (run_ok _ h _)]
  simp only [d.1,true_and,path_twist w P _ h]
theorem closed_lift (P : Mat R) (h : oriented P) (zs : List (R × R))
    (hc : closed P zs) :
    ∃ w, follows P w zs ∧ solution w ∧ w.length = zs.length ∧
      ∀ v, follows P v zs → w = v := by
  have a : agrees P P := ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨w,hw⟩ := decode _ _ h a zs hc.1
  exact ⟨w,hw,(closed_iff _ h _ _ hw).mp hc, (follow_data _ _ h a _ _ hw).2.1,
    fun v hv => unique_word P h zs w v hw hv⟩
def equiv : List (R × R) → List (R × R) → Prop
  | [], [] => True
  | z :: zs, v :: vs => same z v ∧ equiv zs vs
  | _, _ => False
theorem same_classes (P : Mat R) (w : List R) (zs vs : List (R × R))
    (h : follows P w zs) : follows P w vs ↔ equiv zs vs := by
  induction w generalizing P zs vs with
  | nil => cases zs <;> cases vs <;> simp_all [follows,equiv]
  | cons x xs ih =>
    cases zs with
    | nil => simp [follows] at h
    | cons z zs =>
      rw [follows] at h
      cases vs with
      | nil => simp [follows,equiv]
      | cons v vs =>
        rw [follows,equiv,ih _ _ vs h.2]
        have e := h.1
        have hflip : flip (flip v) = v := by
          cases v; simp only [flip,Prod.mk.injEq]; grind
        have hflip' : flip (flip z) = z := by
          cases z; simp only [flip,Prod.mk.injEq]; grind
        simp only [same] at *
        grind
theorem word_walk (P : Mat R) (h : oriented P) (w : List R) (hw : solution w) :
    ∃ zs, follows P w zs ∧ closed P zs ∧ w.length = zs.length ∧
      ∀ vs, follows P w vs ↔ equiv zs vs := by
  obtain ⟨zs,f⟩ := following P w
  exact ⟨zs, f, (closed_iff _ h _ _ f).mpr hw,
    (follow_data P P h ⟨Or.inl rfl,Or.inl rfl⟩ w zs f).2.1,fun v => same_classes P w zs v f⟩
theorem arc (P : Mat R) (h : oriented P) (a b r : List R)
    (u v t : List (R × R)) (f : follows P (a ++ b ++ r) (u ++ v ++ t))
    (ha : a.length = u.length) (hb : b.length = v.length) :
    sign (cross (bot (lastFrame P u)) (top (lastFrame P (u ++ v)))) ↔ sign (K b) := by
  have trunc (Q : Mat R) (c d : List R) (s z : List (R × R))
      (hs : c.length = s.length) (g : follows Q (c ++ d) (s ++ z)) : follows Q c s := by
    induction c generalizing Q s with
    | nil => cases s <;> simp_all [follows]
    | cons x xs ih =>
      cases s with
      | nil => simp at hs
      | cons y ys =>
        simp only [List.cons_append, follows] at g
        exact ⟨g.1, ih _ _ (by simpa using hs) g.2⟩
  have ab := trunc P _ _ _ _ (by simp [ha,hb]) f
  have aa := trunc P _ _ _ _ ha ab
  have eq : agrees P P := ⟨Or.inl rfl,Or.inl rfl⟩
  have e := (follow_data _ _ h eq _ _ aa).2.2.2
  have g := (follow_data _ _ h eq _ _ ab).2.2.1
  rw [concat,assoc] at g
  rw [← signed_edge _ _ _ e, ← path_entry b _ (run_ok P h a)]
  rcases g with g|g <;> rw [g] <;> simp only [sign, cross, flip] <;> grind
theorem binary_edges :
    ∀ x y : Fin 2 × Fin 2, sign (cross x y) ↔
      x ≠ (0,0) ∧ y ≠ (0,0) ∧ x ≠ y := by
  have h : ∀ a b c d : Fin 2, sign (cross (a,b) (c,d)) ↔
      (a,b) ≠ (0,0) ∧ (c,d) ≠ (0,0) ∧ (a,b) ≠ (c,d) := by
    unfold sign
    decide +kernel
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact h a b c d
theorem binary_reduces (w : List (Fin 2)) (h : 5 ≤ w.length) : reducible w := by
  rw [split_iff]
  have ht : turn w false 0 = w := by simp [turn]
  have hh : ∃ t x y, w = t ++ [x,y] := by
    have e := List.reverse_reverse w
    generalize w.reverse = v at e
    have lv : v.length = w.length := by simpa using congrArg List.length e
    match v with
    | [] => simp at lv; omega
    | [_] => simp at lv; omega
    | y::x::us =>
      refine ⟨us.reverse,x,y,?_⟩
      simpa using e.symm
  obtain ⟨t,x,y,he⟩ := hh
  by_cases hy : y = 1
  · refine ⟨false,0,1,by decide,by omega,?_⟩
    rw [ht, he, hy, show (t ++ [x,1]).length - 1 = t.length+1 by simp]
    rw [← List.drop_drop,List.drop_append_of_le_length (Nat.le_refl _),List.drop_length,
        List.nil_append,List.drop_succ_cons,List.drop_zero]
    unfold sign; decide +kernel
  · refine ⟨false,0,2,by decide,by omega,?_⟩
    rw [ht, he, show (t ++ [x,y]).length - 2 = t.length by simp,
       List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,List.nil_append]
    have hx : ∀ a b : Fin 2, b ≠ 1 → sign (K [a,b]) := by
      unfold sign
      decide +kernel
    exact hx x y hy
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
theorem distribute (l : List α) (u v : Int) (f g : α → Int) :
    total l (fun a => u*f a - v*g a) = u*total l f - v*total l g := by
  induction l with
  | nil => simp [total]
  | cons a t ih => simp only [total,List.map_cons,List.sum_cons] at *; rw [ih]; grind
theorem scale (l : List α) (u : Int) (f : α → Int) :
    total l (fun a => u*f a) = u*total l f := by
  induction l with
  | nil => simp [total]
  | cons a t ih => simp only [total,List.map_cons,List.sum_cons] at *; rw [ih]; grind
theorem swap (l : List α) (m : List β) (f : α → β → Int) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    simp [total]
    induction m with
    | nil => rfl
    | cons a t ih => simpa using ih
  | cons a t ih =>
    change total m (f a) + total t _ = _
    rw [ih]
    clear ih
    simp only [total,List.map_cons,List.sum_cons]
    induction m with
    | nil => rfl
    | cons b r hr => simp only [List.map_cons,List.sum_cons]; omega
theorem incExc (d : List D) (f : D → Bool) :
    total (subsets d) (fun s => alt s * hit (s.all f)) = 1 - hit (d.any f) := by
  induction d with
  | nil => simp [subsets,total,alt,hit]
  | cons x t ih =>
    rw [subsets]
    simp only [total,List.map_append,List.sum_append,List.map_map] at *
    rw [ih]
    cases he : f x with
    | false =>
      simp [Function.comp_def,he,hit]
      induction (subsets t) with
      | nil => simp
      | cons a l h => simpa using h
    | true =>
      have neg (l : List (List D)) :
          (l.map (fun s => alt (x::s) * hit ((x::s).all f))).sum =
            - (l.map (fun s => alt s * hit (s.all f))).sum := by
        induction l with
        | nil => simp
        | cons a r hr =>
          simp only [List.map_cons,List.sum_cons,List.all_cons,he,Bool.true_and]
          have : alt (x::a) = -alt a := by simp [alt,Int.pow_succ]
          rw [this]; grind
      simp only [Function.comp_def,neg,ih,List.any_cons,he,Bool.true_or]
      simp [hit]; omega
def obstruct (d : List D) (a b : D → Bool) :=
  hit (d.any b && !(d.any fun x => a x && b x))
theorem per_pair (d : List D) (a b : D → Bool) :
    obstruct d a b = total (subsets d)
      (fun s => (alt s * (hit (s.all a)-1))*hit (s.all b)) := by
  let c := fun x => a x && b x
  have hc (s : List D) : hit (s.all c) = hit (s.all a)*hit (s.all b) := by
    have eq : s.all c = (s.all a && s.all b) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,c,Bool.and_eq_true,forall_and]
    rw [eq]
    cases s.all a <;> cases s.all b <;> decide
  have aux (s : List D) :
      alt s*(hit (s.all a)-1)*hit (s.all b) =
      1*(alt s*hit (s.all c))-1*(alt s*hit (s.all b)) := by rw [hc]; grind
  simp only [aux]
  rw [distribute,incExc,incExc]
  have sub : d.any c = true → d.any b = true := by
    simp only [List.any_eq_true,c,Bool.and_eq_true]
    rintro ⟨i,hi,_,hb⟩
    exact ⟨i,hi,hb⟩
  change hit (d.any b && !(d.any c)) = _
  cases he : d.any c <;> cases hb : d.any b <;> simp_all [hit]
theorem weighted (d : List D) (A B : List (D → Bool)) :
    total A (fun a => total B (fun b => obstruct d a b)) =
    total (subsets d) (fun s =>
      (alt s * total A (fun a => hit (s.all a)-1)) *
        total B (fun b => hit (s.all b))) := by
  simp only [per_pair]
  have h (a : D → Bool) :
      total B (fun b => total (subsets d)
        (fun s => alt s*(hit (s.all a)-1)*hit (s.all b))) =
      total (subsets d) (fun s => total B
        (fun b => alt s*(hit (s.all a)-1)*hit (s.all b))) := swap _ _ _
  simp only [h,scale]
  rw [swap]
  unfold total
  congr 1
  apply List.map_congr_left
  intro s _
  have aux (l : List (D → Bool)) :
      (l.map (fun a => alt s*(hit (s.all a)-1)*(B.map (fun b => hit (s.all b))).sum)).sum =
      alt s*(l.map (fun a => hit (s.all a)-1)).sum*(B.map (fun b => hit (s.all b))).sum := by
    induction l with
    | nil => simp
    | cons a r hr => simp only [List.map_cons,List.sum_cons,hr]; grind
  exact aux A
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
theorem affine (l : List X) (f g : X → Int) (a b c : Int) :
    total l (fun z => a*f z + b + c*g z) =
      a * total l f + b * (l.length : Int) + c * total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *
    grind
variable {N : X → List X} {e d : X → X → Bool} {p : Int}
variable [BEq X] (h : Laws N e d p)
include h
theorem three (x y : X) : walks N e y 2 x =
    p * hit (e x y) + 2*(p-1) + 2*hit (d x y) := by
  have a : walks N e y 1 = fun z =>
      p*hit (z == y) + 2 + (-2)*hit (d z y) := by
    funext z
    rw [h.common]
    grind
  change total (N x) (walks N e y 1) = _
  rw [a, affine (N x) (fun z => hit (z == y)) (fun z => hit (d z y)),
    h.single,h.lines,h.degree]
  grind
theorem four (x y : X) : walks N e y 3 x =
    p^2 * hit (x == y) + 2*(p^2+1) + (-2*(p+1))*hit (d x y) := by
  change total (N x) (walks N e y 2) = _
  rw [show walks N e y 2 = _ from funext (fun z => three h z y),
    affine (N x) (fun z => hit (e z y)) (fun z => hit (d z y)),
    h.lines,h.degree]
  have a : total (N x) (fun z => hit (e z y)) = _ := h.common x y
  rw [a]
  grind
theorem five (x y : X) : walks N e y 4 x =
    p^2 * hit (e x y) + 2*(p^3-1) + 2*(p+1)*hit (d x y) := by
  change total (N x) (walks N e y 3) = _
  rw [show walks N e y 3 = _ from funext (fun z => four h z y),
    affine (N x) (fun z => hit (z == y)) (fun z => hit (d z y)),
    h.single,h.lines,h.degree]
  grind
omit h [BEq X] in
theorem bounds (l : List X) (f : X → Int) (a b c : Int)
    (hf : ∀ z, a ≤ c*f z ∧ c*f z ≤ b) :
    a*(l.length : Int) ≤ c*total l f ∧ c*total l f ≤ b*(l.length : Int) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have hx := hf x
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *
    grind
theorem uniform (hp : 3 ≤ p) (k : Nat) (x y : X) :
    2*(p-2)*p^(k+4) ≤ (p^2-1)*walks N e y (k+4) x ∧
    (p^2-1)*walks N e y (k+4) x ≤ 2*(p+2)*p^(k+4) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_add, five h]
    have a : 0 ≤ p-3 := by omega
    have a2 : 0 ≤ (p-3)^2 := Int.pow_nonneg a
    have a3 : 0 ≤ (p-3)^3 := Int.pow_nonneg a
    have a4 : 0 ≤ (p-3)^4 := Int.pow_nonneg a
    cases e x y <;> cases d x y <;> simp only [hit, Bool.false_eq_true,
      ↓reduceIte] <;> grind
  | succ k ih =>
    have c := bounds (N x) (walks N e y (k+4)) _ _ _ ih
    rw [h.degree] at c
    rw [show k.succ+4 = (k+4).succ from rfl,Int.pow_succ,walks]
    grind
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
theorem stepDet (v : Frame R) (t : R) : cross (v.u.1+t*v.x.1,v.u.2+t*v.x.2) (Cuts.flip v.x) = 1 := by
    have h := v.det
    simp only [cross,Cuts.flip] at *; grind
def stepV (v : Frame R) (t : R) : Frame R :=
  ⟨(v.u.1+t*v.x.1,v.u.2+t*v.x.2), Cuts.flip v.x, stepDet v t⟩
def nb (l : List R) (v : Frame R) := l.map (stepV v)
theorem turn (v : Frame R) (t : R) :
    cross v.x (stepV v t).x = 1 := by
  have h := v.det
  simp only [stepV,cross] at *
  grind
theorem linear (v w : Frame R) (t : R) :
    cross (stepV v t).x w.x = cross v.u w.x + t*cross v.x w.x := by
  simp only [cross,stepV]; grind
theorem identify (x y z : R × R) (h : cross x y = 1) (a : cross x z = 0) :
    sign (cross y z) ↔ same x z := by
  simp only [sign,same,Cuts.flip,Prod.ext_iff,cross] at *
  grind
theorem both_zero (v w : Frame R) (a : cross v.x w.x = 0) :
    cross v.u w.x ≠ 0 := by
  have h := v.det
  have g := w.det
  intro b
  have e : w.x.1 = 0 ∧ w.x.2 = 0 := by
    simp only [cross] at *; grind
  simp only [cross,e.1,e.2] at g; grind
theorem same_step (v w : Frame R) (t : R) :
    same (stepV v t).x w.x ↔
    sign (cross v.x w.x) ∧ cross (stepV v t).x w.x = 0 := by
  have h := turn v t
  have a : cross (stepV v t).x (Cuts.flip v.x) = 1 := (stepV v t).det
  constructor
  · simp only [same,Cuts.flip,sign,cross,Prod.ext_iff] at *
    grind
  · rintro ⟨e,b⟩
    apply (identify _ _ _ a b).mp
    simp only [sign,Cuts.flip,cross] at *; grind
theorem frame_complete (v w : Frame R) :
    sign (cross v.x w.x) ↔ ∃ t, same (stepV v t).x w.x := by
  constructor
  · intro h
    have ne : cross v.x w.x ≠ 0 := by unfold sign at h; grind
    have hi := Field.mul_inv_cancel ne
    exact ⟨-cross v.u w.x*(cross v.x w.x)⁻¹,(same_step v w _).mpr
      ⟨h,by rw [linear]; grind⟩⟩
  · rintro ⟨t,h⟩; exact ((same_step v w t).mp h).1
theorem frame_unique (v : Frame R) (s t : R) :
    same (stepV v s).x (stepV v t).x → s=t := by
  intro a
  have e := ((same_step v (stepV v t) s).mp a).2
  have h := v.det
  simp only [stepV,cross] at *
  grind
omit [Field R] in
theorem entries (l : List R) (c : Int) :
    total l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *
    grind
omit [Field R] in
theorem one (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (P : R → Prop)
    (y : R) (eq : ∀ t, P t ↔ t=y) :
    total l (fun t => hit (decide (P t))) = 1 := by
  have h (r : List R) :
      total r (fun t => hit (decide (P t))) =
        ((r.filter (fun t => decide (P t))).length : Int) := by
    induction r with
    | nil => simp [total]
    | cons x r ih =>
      simp only [total,List.map_cons,List.sum_cons,List.filter_cons] at *
      cases decide (P x) <;> simp [hit] at * <;> omega
  have ok := nd.sublist (List.filter_sublist (p := fun t => decide (P t)))
  have p : (l.filter (fun t => decide (P t))).Perm [y] := by
    apply (List.perm_ext_iff_of_nodup ok (by simp)).mpr
    intro x; simp [full,eq]
  rw [h,p.length_eq]; rfl
theorem linear_count (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (a b c : R) (ne : a ≠ 0) :
    total l (fun t => hit (decide (b+t*a=c))) = 1 := by
  have e := Field.mul_inv_cancel ne
  apply one l nd full (fun t => b+t*a=c) ((c-b)*a⁻¹)
  intro t; grind
theorem split_sign (l : List R) (a b : R) (odd : (2:R) ≠ 0) :
    total l (fun t => hit (decide (sign (b+t*a)))) =
    total l (fun t => hit (decide (b+t*a=1))) +
    total l (fun t => hit (decide (b+t*a= -1))) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have h : hit (decide (sign (b+x*a))) =
        hit (decide (b+x*a=1)) + hit (decide (b+x*a= -1)) := by
      have h1 : ¬(b+x*a=1 ∧ b+x*a= -1) := by grind
      by_cases h2 : b+x*a=1 <;> by_cases h3 : b+x*a= -1 <;>
        simp [hit,sign,h2,h3] at * <;> grind
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
theorem mapped (l : List R) (v : Frame R) (f : Frame R → Int) :
    total (nb l v) f = total l (fun t => f (stepV v t)) := by
  simp [total,nb,Function.comp_def]
theorem lines (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (v w : Frame R) :
    total (nb l v) (fun z => hit (line z w)) = 1-hit (line v w) := by
  rw [mapped]
  simp only [line,linear]
  by_cases a : cross v.x w.x = 0
  · have h := both_zero v w a
    simp only [a, show ∀ t : R, cross v.u w.x + t*0 = cross v.u w.x by intro; grind]
    rw [entries]; simp [hit,h]
  · rw [linear_count l nd full _ _ _ a]; simp [hit,a]
theorem common_count (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) (v w : Frame R) :
    Mixing.walks (nb l) edge w 1 v =
    l.length * hit (v == w) + 2*(1-hit (line v w)) := by
  change total (nb l v) (fun z => hit (edge z w)) =
    (l.length : Int) * hit (decide (same v.x w.x)) + _
  rw [mapped]
  simp only [edge,linear,line]
  by_cases a : cross v.x w.x = 0
  · have k := identify _ _ _ v.det a
    simp only [a,show ∀ t : R, cross v.u w.x + t*0 = cross v.u w.x by intro; grind,k]
    rw [entries]; simp [hit]
  · have k : ¬same v.x w.x := by
      simp only [same,Cuts.flip,Prod.ext_iff,cross] at *; grind
    rw [split_sign _ _ _ odd,linear_count l nd full _ _ _ a,linear_count l nd full _ _ _ a]
    simp [hit,k,a]
theorem single (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (v w : Frame R) :
    total (nb l v) (fun z => hit (z == w)) = hit (edge v w) := by
  change total (nb l v) (fun z => hit (decide (same z.x w.x))) = _
  rw [mapped]
  simp only [same_step,edge]
  by_cases a : sign (cross v.x w.x)
  · have ne : cross v.x w.x ≠ 0 := by unfold sign at a; grind
    simp only [a,true_and,linear]
    rw [linear_count l nd full _ _ _ ne]; rfl
  · simp only [a,false_and]; rw [entries]; simp [hit]
theorem laws (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) : Mixing.Laws (nb l) edge line (l.length : Int) :=
  ⟨fun _ => by simp [nb], common_count l nd full odd, lines l nd full, single l nd full⟩
theorem frame_exists (x : R × R) (h : x ≠ (0,0)) :
    ∃ v : Frame R, v.x = x := by
  by_cases k : x.1 = 0
  · have b : x.2 ≠ 0 := by
      intro g; exact h (Prod.ext k g)
    have inv := Field.mul_inv_cancel b
    exact ⟨⟨x,(-(x.2)⁻¹,0),by simp only [cross]; grind⟩,rfl⟩
  · have inv := Field.mul_inv_cancel k
    exact ⟨⟨x,(0,(x.1)⁻¹),by simp only [cross]; grind⟩,rfl⟩
theorem mixing (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) (hp : 3 ≤ (l.length : Int)) (k : Nat) (v w : Frame R) :
    let p : Int := l.length
    let a := Mixing.walks (nb l) edge w (k+4) v
    2*(p-2)*p^(k+4) ≤ (p^2-1)*a ∧ (p^2-1)*a ≤ 2*(p+2)*p^(k+4) :=
  Mixing.uniform (laws l nd full odd) hp k v w
theorem edge_totals (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R) ≠ 0) (v w : Frame R) (a : sign (cross v.x w.x)) :
    let p : Int := l.length
    let T := fun n : Nat => Mixing.walks (nb l) edge w (n-2) v
    T 3 = 2 ∧ T 4 = 3*p-2 ∧ T 5 = 2*p^2+2 ∧ T 6 = 2*p^3+p^2-2 ∧
    T 7 = 2*p^4+2*p^2+2 := by
  have h := laws l nd full odd
  have ey : hit (edge v w) = 1 := by simp [edge,hit,a]
  have ne : cross v.x w.x ≠ 0 := by unfold sign at a; grind
  have dy : hit (line v w) = 0 := by simp [line,hit,ne]
  have neq : ¬ same v.x w.x := by
    simp only [cross,same,Prod.ext_iff,Cuts.flip] at *; grind
  have sy : hit (v == w) = 0 := by
    change hit (decide (same v.x w.x)) = 0
    simp [hit,neq]
  have t3 : Mixing.walks (nb l) edge w 1 v = 2 := by
    rw [h.common,sy,dy]; grind
  have t7 : Mixing.walks (nb l) edge w 5 v =
        2*(l.length : Int)^4+2*(l.length : Int)^2+2 := by
    change total (nb l v) (Mixing.walks (nb l) edge w 4) = _
    have C : total (nb l v) (fun z => hit (edge z w)) = 2 := t3
    rw [show Mixing.walks (nb l) edge w 4 = _ from funext (fun z => Mixing.five h z w),
      Mixing.affine (nb l v) (fun z => hit (edge z w)) (fun z => hit (line z w)),
      C,h.lines,h.degree,dy]
    grind
  refine ⟨t3,?_,?_,?_,t7⟩
  · change Mixing.walks (nb l) edge w 2 v = _
    rw [Mixing.three h,ey,dy]; grind
  · change Mixing.walks (nb l) edge w 3 v = _
    rw [Mixing.four h,sy,dy]; grind
  · change Mixing.walks (nb l) edge w 4 v = _
    rw [Mixing.five h,ey,dy]; grind
theorem forces (a x z b : Frame R)
    (left : sign (cross a.x x.x)) (right : sign (cross z.x b.x)) (eq : same x.x z.x) :
    edge a z = true ∧ edge x b = true := by
  have h := (signed_edge _ _ _ eq).mpr right
  have g : sign (cross a.x z.x) := by
    simp only [same,Prod.ext_iff,sign,cross,Cuts.flip] at eq left ⊢; grind
  simp [edge,h,g]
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
theorem spec (m : Nat) [NeZero m] (w : List Int) (d : D) :
    profile m w d = true ↔ cut (red m w) d.1 d.2.1 d.2.2 := by
  simp [profile,cut,sign]
theorem exhaustive (m : Nat) [NeZero m] (w : List Int) :
    (tests w.length).any (profile m w) = true ↔ reducible (red m w) := by
  rw [List.any_eq_true,split_iff]
  constructor
  · rintro ⟨d,_,h⟩
    exact ⟨_,_,_,(spec m w d).mp h⟩
  · rintro ⟨b,k,r,h⟩
    have le := h.2.1
    have len : (red m w).length = w.length := by simp [red]
    refine ⟨(b,min k w.length,r),?_,(spec m w _).mpr ?_⟩
    · simp [tests]
      cases b <;> simp <;> omega
    · change cut _ b (min k w.length) r
      by_cases hk : k ≤ w.length
      · rwa [Nat.min_eq_left hk]
      · rw [Nat.min_eq_right (by omega)]
        have he : turn (red m w) b w.length = turn (red m w) b k := by
          let t := if b then (red m w).reverse else red m w
          have ht : t.length = w.length := by cases b <;> simp [t,len]
          change t.drop _ ++ t.take _ = t.drop _ ++ t.take _
          rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega),
              List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega)]
        unfold cut; rw [he]; exact h
theorem obstruction {p : Nat} [NeZero p] (odd : p % 2 = 1) (w : List Int)
    (len : 5 ≤ w.length) :
    obstruct (tests w.length) (profile 2 w) (profile p w) = 1 ↔
      reducible (red 2 w) ∧ reducible (red p w) ∧ ¬reducible (red (2*p) w) := by
  have eq : (fun d => profile 2 w d && profile p w d) = profile (2*p) w := by
    funext d
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,spec,crt_cut odd]
  have two := binary_reduces (red 2 w) (by simpa [red] using len)
  unfold obstruct
  rw [eq]
  have he (b : Bool) : hit b = 1 ↔ b = true := by cases b <;> decide
  rw [he,Bool.and_eq_true,Bool.not_eq_true',exhaustive]
  have neg (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  rw [neg,exhaustive]
  simp [two]
theorem per_word {p : Nat} [NeZero p] (odd : p % 2 = 1) (w : List Int)
    (len : 5 ≤ w.length) :
    total (subsets (tests w.length))
      (fun s => alt s*(hit (s.all (profile 2 w))-1)*hit (s.all (profile p w))) = 1 ↔
        reducible (red 2 w) ∧ reducible (red p w) ∧ ¬reducible (red (2*p) w) := by
  rw [← per_pair,obstruction odd w len]
end Profiles
end
section
-- Frieze
open Lean.Grind
open scoped Classical
namespace Frieze
def diagonal (n i j : Nat) : Prop :=
  i + 1 < j ∧ j < n ∧ j + 1 < n + i
theorem diagonal_bounds {n i j : Nat} (h : diagonal n i j) :
    1 ≤ j - i - 1 ∧ j - i - 1 ≤ n - 3 := by
  unfold diagonal at h
  omega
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
theorem cart_mem (l : List X) (r : List Y) (a : X) (b : Y) :
    (a,b) ∈ cart l r ↔ a ∈ l ∧ b ∈ r := by
  simp [cart]
theorem cart_size (l : List X) (r : List Y) :
    (cart l r).length = l.length * r.length := by
  induction l with
  | nil => simp [cart]
  | cons a l ih =>
    change ((r.map (fun b => (a,b))) ++ cart l r).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega
theorem nodup_map (f : X → Y) (l : List X) (nd : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.nodup_cons] at nd
    constructor
    · intro h
      obtain ⟨b,bm,eq⟩ := List.mem_map.mp h
      have e := inj b (by simp [bm]) a (by simp) eq
      exact nd.1 (e ▸ bm)
    · exact ih nd.2 (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
theorem cart_nd (l : List X) (r : List Y) (hl : l.Nodup) (hr : r.Nodup) :
    (cart l r).Nodup := by
  induction l with
  | nil => simp [cart]
  | cons x l ih =>
    change ((r.map (fun b => (x,b))) ++ cart l r).Nodup
    rw [List.nodup_append]
    rw [List.nodup_cons] at hl
    refine ⟨nodup_map _ r hr (by simp),ih hl.2,?_⟩
    rintro a ha b hb rfl
    obtain ⟨y,_,eq⟩ := List.mem_map.mp ha
    rw [← eq,cart_mem] at hb
    exact hl.1 hb.1
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
theorem words_nd (m n : Nat) : (words m n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply nodup_map _ _ (cart_nd _ _ (List.nodup_finRange _) ih)
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    simpa using e
theorem words_mem (m n : Nat) (w : List (Fin m)) :
    w ∈ words m n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.mem_map]
    constructor
    · rintro ⟨⟨x,r⟩,h,rfl⟩
      rw [cart_mem,ih] at h
      simp [h.2]
    · cases w with
      | nil => simp
      | cons a l =>
        intro h
        exact ⟨(a,l),(cart_mem _ _ _ _).mpr ⟨List.mem_finRange a,
          (ih l).mpr (by simpa using h)⟩,rfl⟩
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
theorem sol_mem (m n : Nat) [NeZero m] (w : List (Fin m)) :
    w ∈ solutions m n ↔ w.length = n ∧ solution w := by
  simp [solutions,words_mem]
theorem sol_nd (m n : Nat) [NeZero m] : (solutions m n).Nodup :=
  (words_nd _ _).sublist List.filter_sublist
variable {p : Nat} [NeZero p]
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
theorem cast_nat (m : Nat) [NeZero m] (z : Nat) :
    (IntCast.intCast (z:Int) : Fin m).val = z % m := by
  rw [Fin.val_intCast, ← Int.natCast_emod]; rfl
theorem lift_red (w : List (Fin p)) : red p (integral w) = w := by
  induction w with
  | nil => rfl
  | cons x r ih =>
    change (IntCast.intCast (x.val:Int) : Fin p)::red p (integral r) = _
    rw [ih, show (IntCast.intCast (x.val:Int) : Fin p) = x from
      Fin.ext ((cast_nat _ _).trans (Nat.mod_eq_of_lt x.isLt))]
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
theorem split_int (odd : p % 2 = 1) (w : List Int) :
    splitWord p (red (2*p) w) = (red 2 w,red p w) := by
  have key (x : Int) :
      let a : Fin (2*p) := IntCast.intCast x
      (IntCast.intCast (a.val:Int) : Fin 2) = IntCast.intCast x ∧
      (IntCast.intCast (a.val:Int) : Fin p) = IntCast.intCast x := by
    apply (crt odd _ _).mp
    exact Fin.ext ((cast_nat _ _).trans (Nat.mod_eq_of_lt (Fin.isLt _)))
  induction w with
  | nil => rfl
  | cons x r ih =>
    simp only [splitWord,integral,red,List.map_cons,Prod.mk.injEq] at ih ⊢
    simp only [ih.1,ih.2,(key x).1,(key x).2]
    exact ⟨trivial,trivial⟩
theorem cons_eq {a b : X} {u v : List X} (h : a=b) (g : u=v) : a::u = b::v := by rw [h,g]
theorem split_injective (odd : p % 2 = 1) (u v : List (Fin (2*p)))
    (h : splitWord p u = splitWord p v) : u=v := by
  have inj (a b : List Int) (e : red 2 a = red 2 b ∧ red p a = red p b) :
      red (2*p) a = red (2*p) b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all [red]
    | cons x a ih =>
      cases b with
      | nil => simp [red] at e
      | cons y b =>
        simp only [red,List.map_cons,List.cons.injEq] at e
        have same := (crt odd x y).mpr ⟨e.1.1,e.2.1⟩
        exact cons_eq same (ih b ⟨e.1.2,e.2.2⟩)
  have m := inj (integral u) (integral v) (Prod.mk.inj h)
  simpa only [lift_red] using m
theorem lifts (odd : p % 2 = 1) (a : List (Fin 2)) (b : List (Fin p))
    (h : a.length=b.length) : ∃ w, red 2 w = a ∧ red p w = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all; exact ⟨[],rfl,rfl⟩
  | cons x l ih =>
    cases b with
    | nil => simp at h
    | cons y r =>
      obtain ⟨w,a,b⟩ := ih r (by simpa using h)
      obtain ⟨z,_,u,v⟩ := crt_surj odd x y
      exact ⟨z::w,cons_eq (Fin.ext ((cast_nat _ _).trans u)) a,
        cons_eq (Fin.ext ((cast_nat _ _).trans v)) b⟩
theorem crt_perm (odd : p % 2 = 1) (n : Nat) :
    ((solutions (2*p) n).map (splitWord p)).Perm
      (cart (solutions 2 n) (solutions p n)) := by
  apply (List.perm_ext_iff_of_nodup (nodup_map _ _ (sol_nd _ _)
    (fun x _ y _ => split_injective odd x y)) (cart_nd _ _ (sol_nd _ _) (sol_nd _ _))).mpr
  rintro ⟨a,b⟩
  rw [List.mem_map,cart_mem,sol_mem,sol_mem]
  constructor
  · rintro ⟨w,hw,h⟩
    rw [sol_mem] at hw
    have hs := (crt_solution odd (integral w)).mp (by rw [lift_red]; exact hw.2)
    have eq := Prod.mk.inj h
    rw [← eq.1,← eq.2]
    exact ⟨⟨by simp [red,integral,hw.1],hs.1⟩,⟨by simp [red,integral,hw.1],hs.2⟩⟩
  · rintro ⟨⟨an,sa⟩,⟨bn,sb⟩⟩
    obtain ⟨w,wa,wb⟩ := lifts odd a b (an.trans bn.symm)
    have he : w.length=n := by simpa [red] using (congrArg List.length wa).trans an
    refine ⟨red (2*p) w,(sol_mem _ _ _).mpr ⟨by simp [red,he],?_⟩,?_⟩
    · rw [crt_solution odd,wa,wb]; exact ⟨sa,sb⟩
    · rw [split_int odd,wa,wb]
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
theorem cuts_down (odd : p % 2 = 1) (w : List (Fin (2*p))) (h : rr w) :
    rr (splitWord p w).2 := by
  simp only [rr,decide_eq_true_eq] at h ⊢
  have r := (simultaneous odd (integral w)).mp (by rw [lift_red]; exact h)
  obtain ⟨d,k,m,_,s⟩ := r
  exact (split_iff _).mpr ⟨d,k,m,s⟩
theorem count_cart (l : List X) (r : List Y) (f : Y → Bool) :
    ((cart l r).filter (fun z => f z.2)).length = l.length*(r.filter f).length := by
  induction l with
  | nil => simp [cart]
  | cons x l ih =>
    have e : cart (x::l) r = r.map (fun b => (x,b)) ++ cart l r := rfl
    rw [e,List.filter_append,List.length_append,ih,List.filter_map,List.length_map,
      List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _
theorem split_count (l : List X) (f : X → Bool) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons,List.length_cons]
    cases f x <;> simp <;> omega
theorem projected (odd : p % 2 = 1) (n : Nat) (f : List (Fin p) → Bool) :
    ((solutions (2*p) n).filter (fun w => f (splitWord p w).2)).length =
      (solutions 2 n).length * ((solutions p n).filter f).length := by
  have h := (List.Perm.filter (fun z => f z.2) (crt_perm odd n)).length_eq
  rw [List.filter_map,List.length_map,count_cart] at h
  exact h
theorem reduced_partition (odd : p % 2 = 1) (l : List (List (Fin (2*p))))
    (hl : ∀ w ∈ l, 5 ≤ w.length) :
    (l.filter rr).length + (l.filter (oc p)).length =
    (l.filter (fun w => rr (splitWord p w).2)).length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have len := hl w (by simp)
    have b : rr (splitWord p w).1 = true := by
      simp only [rr,decide_eq_true_eq]
      apply binary_reduces
      simpa [splitWord,red,integral] using len
    specialize ih (fun z hz => hl z (by simp [hz]))
    have o : oc p w = (rr (splitWord p w).2 && !rr w) := by
      unfold oc; rw [b,Bool.true_and]
    simp only [List.filter_cons,o]
    cases h : rr w with
    | true => rw [cuts_down odd w h]; simp; omega
    | false => cases rr (splitWord p w).2 <;> simp <;> omega
theorem strata (odd : p % 2 = 1) (n : Nat) (hn : 5 ≤ n) :
    let W := solutions (2*p) n
    let b := (solutions 2 n).length
    let T := (solutions p n).length
    let R := ((solutions p n).filter rr).length
    let O := (W.filter (oc p)).length
    W.length = b*T ∧
    (W.filter (fun w => !rr w && !rr (splitWord p w).2)).length = b*(T-R) ∧
    (W.filter (fun w => !rr w && rr (splitWord p w).2)).length = O ∧
    (W.filter rr).length = b*R-O := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.length_map,cart_size] using (crt_perm odd n).length_eq
  · have eq : (fun w : List (Fin (2*p)) => !rr w && !rr (splitWord p w).2) =
        (fun w => !rr (splitWord p w).2) := by
      funext w
      cases h : rr w with
      | false => simp
      | true => rw [cuts_down odd w h]; simp
    rw [eq,projected odd n (fun w => !rr w)]
    have split := split_count (solutions p n) rr
    congr 1
    omega
  · apply congrArg List.length
    apply List.filter_congr
    intro w hw
    have len := ((sol_mem _ _ _).mp hw).1
    have b : rr (splitWord p w).1 = true := by
      simp only [rr,decide_eq_true_eq]
      apply binary_reduces
      simpa [splitWord,red,integral,len] using hn
    unfold oc
    rw [b,Bool.true_and,Bool.and_comm]
  · have h := reduced_partition odd (solutions (2*p) n)
      (fun w hw => by rw [((sol_mem _ _ _).mp hw).1]; exact hn)
    rw [projected odd n rr] at h
    omega
theorem four :
    let w : List Int := [4,2,4,2]
    solution (red 6 w) ∧ ¬reducible (red 2 w) ∧
    reducible (red 3 w) ∧ ¬reducible (red 6 w) ∧
    Sieve.obstruct (Profiles.tests w.length) (Profiles.profile 2 w)
      (Profiles.profile 3 w) = 1 := by
  dsimp only
  have h2 : ¬reducible (red 2 [4,2,4,2]) := by
    rw [← Profiles.exhaustive]
    decide +kernel
  have h3 : reducible (red 3 [4,2,4,2]) := by
    rw [← Profiles.exhaustive]
    decide +kernel
  refine ⟨?_,h2,h3,?_,?_⟩
  · change solution (red (2*3) [4,2,4,2])
    rw [crt_solution (by decide)]
    refine ⟨⟨1,Or.inl rfl,?_⟩,⟨-1,Or.inr rfl,?_⟩⟩ <;>
      simp only [M,scalar,mul,Mat.mk.injEq,red,List.map_cons,List.map_nil,step] <;> decide +kernel
  · rw [← Profiles.exhaustive]
    decide +kernel
  · decide +kernel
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
theorem next_paths (n : Nat) (P : B) :
    paths (n+1) P = paths n (mul J P) + paths n (mul K P) := by
  have step : words 2 (n+1) =
      (words 2 n).map (List.cons 0) ++ (words 2 n).map (List.cons 1) := by
    rw [words]
    simp only [cart,show List.finRange 2 = [0,1] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      List.map_map,Function.comp_def]
  simp only [paths,step,List.filter_append,List.filter_map,List.length_append,
    List.length_map,Function.comp_def,M,assoc,J,K,Int.natCast_add]
  rfl
theorem initial (P : B) :
    paths 0 P = if P = I then 1 else 0 := by
  have e : mul (scalar 1) P = P := by
    cases P; simp only [mul,scalar,Mat.mk.injEq]; grind
  unfold paths
  rw [words,List.filter_cons,M,e]
  by_cases h : P = I <;> simp [h]
theorem transitions (n : Nat) :
    paths (n+1) I = paths n J + paths n K ∧
    paths (n+1) J = paths n I + paths n Q ∧
    paths (n+1) K = paths n L + paths n W ∧
    paths (n+1) L = paths n K + paths n J ∧
    paths (n+1) Q = paths n W + paths n L ∧
    paths (n+1) W = paths n Q + paths n I := by
  simp only [next_paths]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem invariant (k : Nat) :
    paths (k+1) I = paths (k+1) L ∧
    paths (k+1) J = paths (k+1) W ∧
    paths (k+1) K = paths (k+1) Q ∧
    paths (k+1) I + paths (k+1) J + paths (k+1) K = 2^k ∧
    6*paths (k+1) I = 2^(k+1)+2*(-1)^(k+1) := by
  induction k with
  | zero =>
    have h := transitions 0
    have eq : paths 0 I = 1 ∧ paths 0 J = 0 ∧ paths 0 K = 0 ∧
        paths 0 L = 0 ∧ paths 0 Q = 0 ∧ paths 0 W = 0 := by
      simp only [initial,I,J,K,L,Q,W,mul,step,scalar,Mat.mk.injEq]
      decide +kernel
    omega
  | succ k ih =>
    have h := transitions (k+1)
    rw [Int.pow_succ 2 (k+1), Int.pow_succ (-1) (k+1),Int.pow_succ 2 k]
    rw [Int.pow_succ 2 k] at ih
    omega
theorem binary_count (n : Nat) (hn : 1 ≤ n) :
    6*((solutions 2 n).length : Int) = 2^n+2*(-1)^n := by
  have eq : ((solutions 2 n).length : Int) = paths n I := by
    have pp : (fun w : List (Fin 2) => decide (solution w)) =
        fun w => decide (mul (M w) I = I) := by
      funext w
      have e : mul (M w) I = M w := by
        generalize M w = p
        cases p; simp only [mul,I,scalar,Mat.mk.injEq]; grind
      rw [e]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨x,h,rfl'⟩
        have g : x=1 := by unfold sign at h; rw [show (-1:Fin 2)=1 by decide] at h; exact h.elim id id
        rw [rfl',g]; rfl
      · exact fun h => ⟨1,.inl rfl,h⟩
    unfold solutions paths
    rw [pp]
  rw [eq]
  cases n with
  | zero => omega
  | succ k => exact (invariant k).2.2.2.2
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
theorem gaps_mem (n i j : Nat) :
    (i,j) ∈ gaps n ↔ i+1<j ∧ j<n := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    rw [gaps,List.mem_append,ih,List.mem_map]
    simp only [Prod.mk.injEq,List.mem_range]
    constructor
    · rintro (h|⟨k,h,hk,jn⟩) <;> omega
    · rintro ⟨a,b⟩
      by_cases h : j=n
      · exact .inr ⟨i,by omega,rfl,h.symm⟩
      · exact .inl ⟨a,by omega⟩
theorem gaps_nd (n : Nat) : (gaps n).Nodup := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    rw [gaps,List.nodup_append]
    refine ⟨ih,nodup_map _ _ List.nodup_range (by simp),?_⟩
    rintro ⟨i,j⟩ h b hb rfl
    simp [gaps_mem] at h
    simp at hb
    omega
theorem exact_tests (n i j : Nat) :
    (i,j) ∈ testList n ↔ diagonal n i j := by
  simp only [testList,List.mem_append,gaps_mem,List.mem_map,List.mem_range,
    Prod.mk.injEq,diagonal]
  constructor
  · rintro (⟨a,b⟩|⟨k,h,g,r⟩) <;> omega
  · rintro ⟨a,b,c⟩
    by_cases h : j<n-1
    · exact .inl ⟨a,h⟩
    · exact .inr ⟨i-1,by omega,by omega,by omega⟩
theorem no_repetition (n : Nat) : (testList n).Nodup := by
  rw [testList,List.nodup_append]
  refine ⟨gaps_nd _,nodup_map _ _ List.nodup_range (by simp),?_⟩
  rintro ⟨i,j⟩ h b hb rfl
  rw [gaps_mem] at h
  obtain ⟨k,_,e⟩ := List.mem_map.mp hb
  simp only [Prod.mk.injEq] at e
  omega
theorem gaps_size (n : Nat) :
    2*(gaps (n+1)).length = n*n-n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gaps,List.length_append,List.length_map,List.length_range]
    have sq : (n+1)*(n+1) = n*n+n+n+1 := by grind
    have ge : n ≤ n*n := by cases n <;> simp [Nat.succ_mul] <;> omega
    omega
theorem size (n : Nat) (h : 3≤n) :
    (testList n).length = n*(n-3)/2 := by
  obtain ⟨k,hk⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  subst n
  rw [testList,List.length_append,List.length_map,List.length_range]
  have a := gaps_size (k+1)
  have sq : (k+1)*(k+1) = (k+3)*k-k+1 := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]
    omega
  have eq : k+3-1 = k+1+1 := by omega
  rw [eq,show k+3-3 = k by omega]
  have ge : 2*k ≤ (k+3)*k := by rw [Nat.add_mul]; omega
  rw [sq] at a
  omega
theorem power_size {X : Type} (l : List X) : (subsets l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega
theorem subset_spec {X : Type} (l s : List X) : s ∈ subsets l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons x l ih =>
    rw [subsets,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (h|⟨r,hr,rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x ((ih _).mp hr)
    · intro h
      cases h with
      | cons _ h => exact .inl h
      | cons_cons _ h => exact .inr ⟨_,(ih _).mpr h,rfl⟩
theorem subsets_nd {X : Type} (l : List X) (d : l.Nodup) :
    (subsets l).Nodup := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    rw [List.nodup_cons] at d
    rw [subsets,List.nodup_append]
    refine ⟨ih d.2,nodup_map _ _ (ih d.2) (by simp),?_⟩
    rintro a ha b hb rfl
    obtain ⟨r,_,e⟩ := List.mem_map.mp hb
    subst a
    exact d.1 (((subset_spec _ _).mp ha).subset (by simp))
def checks (n : Nat) := (subsets (testList n)).erase []
theorem checks_size (n : Nat) (h : 3≤n) :
    (checks n).length = 2^(n*(n-3)/2)-1 := by
  have mem : [] ∈ subsets (testList n) := (subset_spec _ _).mpr (List.nil_sublist _)
  rw [checks,List.length_erase_of_mem mem,power_size,size n h]
theorem short_checks :
    (checks 5).length = 31 ∧ (checks 6).length = 511 ∧ (checks 7).length = 16383 := by
  rw [checks_size 5 (by decide),checks_size 6 (by decide),checks_size 7 (by decide)]
  decide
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
theorem same_iff (v z w : Frame R) (h : same v.x z.x) : same v.x w.x ↔ same z.x w.x := by
  simp only [same,Cuts.flip,Prod.ext_iff] at *; grind
theorem select_classes (L : List (Frame R)) :
    ∃ X : List (Frame R), ∀ v : Frame R, total X (fun w => hit (v == w)) =
      hit (L.any (fun w => v == w)) := by
  induction L with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons a L ih =>
    obtain ⟨X,hx⟩ := ih
    by_cases h : L.any (fun w => a == w)
    · refine ⟨X,fun v => ?_⟩
      rw [hx,List.any_cons]
      by_cases k : v == a
      · have e : (fun w => v == w) = (fun w => a == w) := by
          funext w
          change decide (same v.x w.x) = decide (same a.x w.x)
          change decide (same v.x a.x) = true at k
          rw [same_iff v a w (_root_.of_decide_eq_true k)]
        rw [e,h]
        simp
      · simp [k]
    · refine ⟨a::X,fun v => ?_⟩
      change hit (v == a) + total X _ = _
      rw [hx,List.any_cons]
      by_cases k : v == a
      · have e : (fun w => v == w) = (fun w => a == w) := by
          funext w
          change decide (same v.x w.x) = decide (same a.x w.x)
          change decide (same v.x a.x) = true at k
          rw [same_iff v a w (_root_.of_decide_eq_true k)]
        rw [e]
        simp [k,h,hit]
      · simp [k,hit]
theorem transversal_exists (l : List R) (full : ∀ x, x ∈ l) :
    ∃ X : List (Frame R), transversal X := by
  have ex (x : R × R) : ∃ v : Frame R, x ≠ (0,0) → v.x=x := by
    by_cases h : x = (0,0)
    · exact ⟨⟨(1,0),(0,1),by simp only [cross]; grind⟩,fun p => (p h).elim⟩
    · obtain ⟨v,e⟩ := frame_exists x h
      exact ⟨v, fun _ => e⟩
  let g := fun x => Classical.choose (ex x)
  obtain ⟨X,h⟩ := select_classes ((Strata.cart l l).map g)
  refine ⟨X,fun v => ?_⟩
  have ne : v.x ≠ (0,0) := by
    have q := v.det
    intro bad
    rw [bad] at q
    simp only [cross] at q; grind
  have k : ((Strata.cart l l).map g).any (fun w => v == w) := by
    refine List.any_eq_true.mpr ⟨g v.x,List.mem_map.mpr
      ⟨v.x,(Strata.cart_mem _ _ _ _).mpr ⟨full _,full _⟩,rfl⟩,?_⟩
    change decide (same v.x (g v.x).x) = true
    exact _root_.decide_eq_true (Or.inl (Classical.choose_spec (ex v.x) ne).symm)
  rw [h,k]
  rfl
theorem sym_edge (v w : Frame R) : edge v w = edge w v := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,sign,cross]; grind
theorem sym_line (v w : Frame R) : line v w = line w v := by
  apply Bool.eq_iff_iff.mpr
  simp only [line,cross]; grind
def invariant (f : Frame R → Int) := ∀ v w : Frame R, same v.x w.x → f v = f w
theorem adj_inv (w : Frame R) : invariant (fun v => hit (edge v w)) := by
  intro a b h
  simp only [edge,hit,decide_eq_true_eq,signed_edge a.x _ _ h]
theorem line_inv (w : Frame R) : invariant (fun v => hit (line v w)) := by
  intro a b h
  have k : cross a.x w.x = 0 ↔ cross b.x w.x = 0 := by
    simp only [same,cross,Cuts.flip,Prod.ext_iff] at *
    grind
  simp only [line,hit,decide_eq_true_eq,k]
theorem measure (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (X : List (Frame R)) (hx : transversal X)
    (v : Frame R) (f : Frame R → Int) (hf : invariant f) :
    total X (fun w => hit (edge v w)*f w) = total (nb l v) f := by
  have h (w : Frame R) : hit (edge v w)*f w =
      total (nb l v) (fun z => hit (z == w)*f w) := by
    rw [← Farey.single l nd full,Int.mul_comm]
    simp only [Int.mul_comm _ (f w),scale]
  simp only [h]
  rw [swap]
  congr 1
  funext z
  have eq (w : Frame R) : hit (z == w)*f w = f z*hit (z == w) := by
    by_cases p : same z.x w.x
    · rw [hf z w p,Int.mul_comm]
    · change hit (decide (same z.x w.x))*_ = _*hit (decide (same z.x w.x))
      simp [p,hit]
  simp only [eq,scale,hx z,Int.mul_one]
theorem degree (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (X : List (Frame R)) (hx : transversal X) (v : Frame R) :
    total X (fun w => hit (edge v w)) = (l.length : Int) := by
  simpa [Farey.entries,nb] using measure l nd full X hx v (fun _ => 1) (by intro _ _ _;rfl)
theorem twice (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (X : List (Frame R)) (hx : transversal X) (f : Frame R → Int) (hf : invariant f) :
    total X (fun v => total (nb l v) f) = (l.length : Int)*total X f := by
  simp only [← measure l nd full X hx _ f hf]
  rw [swap]
  have eq (w : Frame R) :
      total X (fun z => hit (edge z w)*f w) = l.length*f w := by
    simp only [sym_edge _ w,Int.mul_comm _ (f w),scale,degree l nd full X hx]
  simp only [eq,scale]
theorem sizes (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X) (w : Frame R) :
    let p : Int := l.length
    2*(X.length : Int) = p^2-1 ∧
    2*total X (fun v => hit (line v w)) = p-1 := by
  have a := twice l nd full X hx _ (adj_inv w)
  have b := twice l nd full X hx _ (line_inv w)
  have hn (v : Frame R) :
      total (nb l v) (fun z => hit (edge z w)) =
      (l.length : Int)*hit (w == v) + 2 + (-2)*hit (line v w) := by
    have h := Farey.common_count l nd full odd v w
    have s : (v == w) = (w == v) := by
      change decide (same v.x w.x) = decide (same w.x v.x)
      apply Bool.eq_iff_iff.mpr
      simp only [same,Cuts.flip,Prod.ext_iff,decide_eq_true_eq]; grind
    rw [s] at h
    change total (nb l v) (fun z => hit (edge z w)) = _ at h
    grind
  simp only [hn,Mixing.affine,hx w] at a
  simp only [sym_edge _ w,degree l nd full X hx] at a
  have hsub (v : Frame R) : total (nb l v) (fun z => hit (line z w)) =
      1*1-1*hit (line v w) := by rw [Farey.lines l nd full];grind
  simp only [hsub,distribute,Farey.entries] at b
  have pos : (l.length : Int) ≠ 0 := by
    have m := List.length_pos_of_mem (full 0)
    omega
  have h : (l.length : Int)*(2*total X (fun v => hit (line v w))-l.length+1)=0 := by grind
  have c := (Int.mul_eq_zero.mp h).resolve_left pos
  dsimp only
  constructor <;> grind
theorem parallel (v z w : Frame R) (h : line z v) :
    line z w = line v w := by
  have aux (a b c : Frame R) (hab : cross a.x b.x = 0) (hac : cross a.x c.x = 0) :
      cross b.x c.x = 0 := by
    have d := a.det
    simp only [cross] at *
    grind
  have g := h
  rw [sym_line] at g
  apply Bool.eq_iff_iff.mpr
  simp only [line,decide_eq_true_eq] at *
  exact ⟨aux z v w h,aux v z w g⟩
theorem two_lines (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X) (v w : Frame R) :
    2*total X (fun z => hit (line z v)*hit (line z w)) =
    (l.length-1 : Int)*hit (line v w) := by
  have key (z : Frame R) : hit (line z v)*hit (line z w) =
      hit (line v w)*hit (line z v) := by
    by_cases k : line z v
    · rw [parallel v z w k,Int.mul_comm]
    · simp [k,hit]
  simp only [key,scale]
  have h := (sizes l nd full odd X hx v).2
  grind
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
      hit (line z (a f))*hit (line z (b f)))) = (p-1)*Z := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show total X (fun _ => 1) = X.length by simp [entries]]
    rw [entries,Int.mul_comm]
  · simp only [degree l nd full X hx,entries,Int.mul_comm]
  · rw [← scale]
    simp only [(sizes l nd full odd X hx _).2,entries]
    grind
  · have both (v w : Frame R) : total X (fun z => hit (edge v z)*hit (edge z w)) =
        (l.length : Int)*hit (v == w)+2+(-2)*hit (line v w) := by
      rw [measure l nd full X hx v _ (adj_inv w)]
      change Mixing.walks (nb l) edge w 1 v = _
      rw [common_count l nd full odd]
      grind
    simp only [both,Mixing.affine]
    grind
  · have mixed (v w : Frame R) : total X (fun z => hit (edge v z)*hit (line z w)) =
        1*1-1*hit (line v w) := by
      rw [measure l nd full X hx v _ (line_inv w),Farey.lines l nd full]
      grind
    simp only [mixed,distribute,entries]
    grind
  · rw [← scale]
    simp only [two_lines l nd full odd X hx,scale]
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
theorem factor (f : V → A) (b : List V) (p : Part V) :
    score f (b::p) = block f b*score f p := by
  have e : respects f (b::p) ↔ mono f b ∧ respects f p := by simp [respects]
  simp only [score,mu,block,e]
  split <;> split <;> split <;> grind
theorem singleton (f : V → A) (x : V) (p : Part V) :
    score f ([x]::p) = score f p := by
  rw [factor]
  simp [block,mono,weight,fact]
theorem insertion (f : V → A) (x : V) (b : List V) (ne : b≠[]) :
    block f (x::b) = -(matchesAt f x b)*block f b := by
  have inc : weight (b.length+1) = -(b.length : Int)*weight b.length := by
    cases b with
    | nil => contradiction
    | cons y t =>
      simp only [List.length_cons,weight,Nat.add_sub_cancel,fact,Int.pow_succ]
      grind
  by_cases good : mono f (x::b)
  · have ok : mono f b := fun u a v c => good u (by simp [a]) v (by simp [c])
    have eq : matchesAt f x b = b.length := by
      have aux : b.map (fun y => hit (decide (f y=f x))) = b.map (fun _ => (1:Int)) := by
        apply List.map_congr_left
        intro y h
        simp [hit,good y (by simp [h]) x (by simp)]
      unfold matchesAt
      have c := Farey.entries b 1
      simp only [total,aux] at *
      grind
    simp [block,good,ok,eq,inc]
  · by_cases ok : mono f b
    · have h (y : V) (m : y ∈ b) : f y ≠ f x := by
        intro e
        apply good
        simp only [mono,List.mem_cons]
        unfold mono at ok
        grind
      have e : matchesAt f x b = 0 := by
        have aux : b.map (fun y => hit (decide (f y=f x))) = b.map (fun _ => (0:Int)) := by
          apply List.map_congr_left
          intro y m
          simp [hit,h y m]
        simp only [matchesAt,total,aux]
        simpa [total] using Farey.entries b 0
      simp [block,good,e]
    · simp [block,good,ok]
theorem flatten (x : V) (p q : Part V) (h : q ∈ attach x p) :
    q.flatten.Perm (x::p.flatten) ∧
    ((∀ b ∈ p, b≠[]) → ∀ b ∈ q, b≠[]) := by
  induction p generalizing q with
  | nil => simp [attach] at h
  | cons b p ih =>
    simp only [attach,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨y,hy,rfl⟩
    · simp
    · obtain ⟨e,d⟩ := ih y hy
      refine ⟨?_,?_⟩
      · rw [List.flatten_cons,List.flatten_cons]
        exact (List.Perm.append_left b e).trans List.perm_middle
      · simp only [List.forall_mem_cons]
        grind
theorem canonical (s : List V) (p : Part V) (m : p ∈ partitions s) :
    p.flatten.Perm s ∧ ∀ b ∈ p, b≠[] := by
  induction s generalizing p with
  | nil => simp [partitions] at m; simp [m]
  | cons x s ih =>
    rw [partitions,List.mem_flatMap] at m
    obtain ⟨q,hq,m⟩ := m
    obtain ⟨e,d⟩ := ih q hq
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨.cons x e,by rw [List.forall_mem_cons];exact ⟨by simp,d⟩⟩
    · have h := flatten x q p k
      exact ⟨h.1.trans (.cons _ e),h.2 d⟩
noncomputable def remove (x : V) (p : Part V) :=
  p.flatMap fun b => if x ∈ b then (if b.tail=[] then [] else [b.tail]) else [b]
theorem remove_fresh (x : V) (p : Part V) (k : x ∉ p.flatten) :
    remove x p=p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [List.flatten_cons,List.mem_append,not_or] at k
    unfold remove at *
    simp [k.1,ih k.2]
theorem parent (x : V) (p q : Part V) (k : x ∉ p.flatten) (d : ∀ b ∈ p, b≠[])
    (m : q ∈ ([x]::p)::attach x p) : remove x q = p := by
  rcases List.mem_cons.mp m with rfl|m
  · have e := remove_fresh _ _ k
    unfold remove at *
    simp [e]
  · induction p generalizing q with
    | nil => simp [attach] at m
    | cons b p ih =>
      simp only [List.flatten_cons,List.mem_append,not_or] at k
      rw [List.forall_mem_cons] at d
      simp only [attach,List.mem_cons,List.mem_map] at m
      rcases m with rfl|⟨y,my,rfl⟩
      · have e := remove_fresh _ _ k.2
        unfold remove at *
        simp [d.1,e]
      · have e := ih y k.2 d.2 (List.mem_cons_of_mem _ my) my
        unfold remove at *
        simp [k.1,e]
theorem child_nd (x : V) (p : Part V) (k : x ∉ p.flatten) (d : ∀ b ∈ p, b≠[]) :
    (([x]::p)::attach x p).Nodup := by
  induction p with
  | nil => simp [attach]
  | cons b p ih =>
    simp only [List.flatten_cons,List.mem_append,not_or] at k
    rw [List.forall_mem_cons] at d
    have n := (List.nodup_cons.mp (ih k.2 d.2)).2
    have nd := Strata.nodup_map (b::·) _ n (by simp)
    rw [attach,List.nodup_cons,List.nodup_cons]
    simp only [List.mem_cons,List.cons.injEq,List.mem_map,nd]
    have u : [x]≠b := by rintro rfl; simp at k
    have w : x::b≠b := by intro e; have := congrArg List.length e; simp at this
    grind
theorem partitions_nd (s : List V) (d : s.Nodup) : (partitions s).Nodup := by
  induction s with
  | nil => simp [partitions]
  | cons x s ih =>
    rw [List.nodup_cons] at d
    rw [partitions]
    have h := ih d.2
    have ok (p : Part V) (m : p ∈ partitions s) : x ∉ p.flatten ∧ ∀ b ∈ p, b≠[] := by
      have t := canonical _ _ m
      exact ⟨fun k => d.1 (t.1.mem_iff.mp k), t.2⟩
    clear ih
    generalize partitions s = r at *
    induction r with
    | nil => simp
    | cons p r ihr =>
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons,List.nodup_append]
      have k := ok p (by simp)
      refine ⟨child_nd x p k.1 k.2,?_,?_⟩
      · apply ihr h.2
        intro q m;exact ok q (by simp [m])
      · intro a m b n eq
        subst b
        obtain ⟨q,mq,t⟩ := List.mem_flatMap.mp n
        have j := ok q (by simp [mq])
        have e := (parent x p a k.1 k.2 m).symm.trans (parent x q a j.1 j.2 t)
        exact h.1 (e.symm ▸ mq)
theorem attached (f : V → A) (x : V) (p : Part V) (d : ∀ b ∈ p, b≠[]) :
    total (attach x p) (score f) = -(matchesAt f x p.flatten)*score f p := by
  induction p with
  | nil => simp [total,attach,matchesAt]
  | cons b p ih =>
    rw [List.forall_mem_cons] at d
    rw [attach]
    have e : total ((attach x p).map (b::·)) (score f) =
        block f b*total (attach x p) (score f) := by
      rw [← scale]
      simp [total,Function.comp_def,factor]
    change score f ((x::b)::p) + total _ _ = _
    rw [e,ih d.2,factor,insertion f x b d.1,factor]
    simp only [matchesAt,total,List.flatten_cons,List.map_append,List.sum_append]
    grind
theorem flat_total {X Y : Type} (l : List X) (g : X → List Y) (f : Y → Int) :
    total (l.flatMap g) f = total l (fun t => total (g t) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [ih]
theorem sum_congr (l r : List Int) (p : l.Perm r) : l.sum=r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons];grind
  | trans _ _ ih jh => exact ih.trans jh
theorem recurrence (f : V → A) (x : V) (s : List V) :
    total (partitions (x::s)) (score f) =
    (1-matchesAt f x s)*total (partitions s) (score f) := by
  rw [partitions,flat_total,← scale]
  unfold total
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := canonical s p hp
  have e : matchesAt f x p.flatten = matchesAt f x s :=
    sum_congr _ _ (h.1.map _)
  change score f ([x]::p) + total (attach x p) _ = _
  rw [singleton,attached f x p h.2,e]
  grind
theorem inversion (f : V → A) (s : List V) :
    total (partitions s) (score f) = hit (decide (s.map f).Nodup) := by
  induction s with
  | nil => simp [partitions,total,score,respects,mu,hit]
  | cons x s ih =>
    rw [recurrence,ih,List.map_cons]
    by_cases d : (s.map f).Nodup
    · have eq : matchesAt f x s = hit (decide (f x ∈ s.map f)) := by
        have sub (t : List A) (k : t.Nodup) :
            total t (fun y => hit (decide (y = f x))) = hit (decide (f x ∈ t)) := by
          induction t with
          | nil => simp [total,hit]
          | cons y t ih =>
            rw [List.nodup_cons] at k
            change hit (decide (y=f x)) + total t _ = _
            rw [ih k.2]
            by_cases e : y=f x
            · subst y; simp [hit,k.1]
            · simp [hit,e,Ne.symm e]
        simpa [total,Function.comp_def,matchesAt] using sub (s.map f) d
      rw [eq]
      by_cases e : f x ∈ s.map f <;> simp [hit,d,e]
    · simp [hit,d]
theorem by_partition (s : List V) (maps : List (V → A)) :
    total maps (fun f => hit (decide (s.map f).Nodup)) =
    total (partitions s) (fun p =>
      mu p * total maps (fun f => hit (decide (respects f p)))) := by
  have e (f : V → A) (p : Part V) :
      score f p = mu p*hit (decide (respects f p)) := by
    by_cases h : respects f p <;> simp [score,hit,h]
  simp only [← inversion,← scale,← e]
  exact swap _ _ _
def relation (p : Part V) (x y : V) := ∃ b ∈ p, x ∈ b ∧ y ∈ b
theorem quotient_maps (p : Part V) (f : V → A) :
    respects f p ↔ ∃ g : Quot (relation p) → A,
       (∀ x, g (Quot.mk (relation p) x) = f x) ∧
       ∀ h : Quot (relation p) → A, (∀ x, h (Quot.mk (relation p) x) = f x) → h=g := by
  constructor
  · intro k
    have good : ∀ a b, relation p a b → f a=f b := by
      rintro x y ⟨b,h,s,t⟩
      exact k b h x s y t
    refine ⟨Quot.lift f good,fun _ => rfl,?_⟩
    intro h hh
    funext u
    induction u using Quot.ind with
    | _ x => exact hh x
  · rintro ⟨g,h,_⟩ b m x i y j
    rw [← h x,← h y]
    exact congrArg g (Quot.sound ⟨b,m,i,j⟩)
open Lean.Grind Farey Cuts
variable {R : Type} [Field R]
theorem common_parallel (v w z : Frame R) (h : edge v z) (g : edge z w)
    (d : line v w) : same v.x w.x := by
  simp only [edge,line,decide_eq_true_eq] at h g d
  obtain ⟨s,a⟩ := (frame_complete v z).mp h
  have b := (signed_edge _ _ _ a).mpr g
  rw [linear,d,show s*0=0 by grind,show cross v.u w.x+0=cross v.u w.x by grind] at b
  exact (identify _ _ _ v.det d).mp b
theorem three_common (v w x y z : Frame R) (vx : edge v x) (vy : edge v y) (vz : edge v z)
    (xw : edge x w) (yw : edge y w) (zw : edge z w) (ne : ¬same v.x w.x) :
    same x.x y.x ∨ same x.x z.x ∨ same y.x z.x := by
  have nz : cross v.x w.x ≠ 0 := by
    intro eq
    exact ne (common_parallel v w x vx xw (by simp [line,eq]))
  have inv := Field.mul_inv_cancel nz
  simp only [edge,decide_eq_true_eq] at vx vy vz xw yw zw
  obtain ⟨r,hr⟩ := (frame_complete v x).mp vx
  obtain ⟨s,hs⟩ := (frame_complete v y).mp vy
  obtain ⟨t,ht⟩ := (frame_complete v z).mp vz
  have a := (signed_edge _ _ _ hr).mpr xw
  have b := (signed_edge _ _ _ hs).mpr yw
  have c := (signed_edge _ _ _ ht).mpr zw
  simp only [linear,sign] at a b c
  have eq : r=s ∨ r=t ∨ s=t := by grind
  rcases eq with e|e|e
  · subst r;exact Or.inl ((Delete.same_iff _ _ _ hr).mp hs)
  · subst r;exact Or.inr (Or.inl ((Delete.same_iff _ _ _ hr).mp ht))
  · subst s;exact Or.inr (Or.inr ((Delete.same_iff _ _ _ hs).mp ht))
end Mobius
end
section
-- Arcs
open Cuts Lean.Grind Frieze Diagonals Sieve
open scoped Classical
namespace Arcs
variable {R : Type} [CommRing R]
def reflect (P : Mat R) : Mat R := ⟨P.a,-P.c,-P.b,P.d⟩
theorem backward (w : List R) : M w.reverse = reflect (M w) := by
  induction w with
  | nil => simp only [List.reverse_nil,M,reflect,scalar,Mat.mk.injEq];grind
  | cons a w ih =>
    rw [List.reverse_cons,concat,one,ih,M]
    simp only [reflect,step,mul,Mat.mk.injEq];grind
theorem back (w : List R) : solution w.reverse ↔ solution w := by
  unfold solution
  rw [backward]
  simp only [reflect,scalar,Mat.mk.injEq]
  cases M w
  simp only [Mat.mk.injEq];grind
theorem rotate (l r : List R) (h : solution (l++r)) : solution (r++l) := by
  obtain ⟨s,d,e⟩ := h
  rw [concat] at e
  refine ⟨s,d,?_⟩
  rw [concat]
  have a := det l
  have t : mul (M l) (mul (M r) (M l)) = mul (scalar s) (M l) := by
    rw [e]
    simp only [mul,scalar,Mat.mk.injEq];grind
  rw [←assoc] at t
  generalize mul (M l) (M r) = D at *
  cases D
  simp only [mul,scalar,Mat.mk.injEq] at t ⊢
  grind
theorem complement (u b : List R) (x y : R) (h : solution ((x::(b++[y]))++u))
    (hu : sign (K u)) : sign (K b) := by
  obtain ⟨s,d,e⟩ := h
  rw [concat] at e
  have a := det u
  have k : (M (x::(b++[y]))).d = s*(M u).a := by
    simp only [mul,scalar,Mat.mk.injEq] at e
    grind
  rw [M,concat,one] at k
  simp only [sign,K,mul,step] at k d hu ⊢
  grind
def inner (w : List R) :=
  ∃ a u b : List R, w=a++u++b ∧ 1≤a.length ∧ 1≤b.length ∧
      3≤a.length+b.length ∧ 1≤u.length ∧ sign (K u)
theorem across (l v r : List R) (h : solution (l++v++r))
    (hv : 3≤v.length) (hu : 1≤(r++l).length) (k : sign (K (r++l))) :
    inner (l++v++r) := by
  have hs : solution (v++(r++l)) := by
    rw [List.append_assoc] at h
    simpa [List.append_assoc] using rotate l (v++r) h
  cases v with
  | nil => simp at hv
  | cons x v =>
    obtain ⟨b,y,he⟩ : ∃ b y, v=b++[y] := by
      have t := List.reverse_reverse v
      generalize v.reverse = z at t
      cases z with
      | nil => simp at t;subst v;simp at hv
      | cons y z => exact ⟨z.reverse,y,by simpa using t.symm⟩
    subst v
    refine ⟨l++[x],b,y::r,by simp,?_,?_,?_,?_,complement _ _ _ _ hs k⟩ <;>
      simp only [List.length_append,List.length_cons,List.length_nil] at * <;> omega
theorem suffix (l r v u : List R) (h : solution (l++r))
    (eq : r++l=v++u) (hv : 3≤v.length) (hu : 1≤u.length) (k : sign (K u)) :
    inner (l++r) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a,rfl,rfl⟩|⟨b,rfl,rfl⟩
  · by_cases e : a=[]
    · subst a
      simpa using across u r [] (by simpa using h) (by simpa using hv)
        (by simpa using hu) (by simpa using k)
    by_cases f : r=[]
    · subst r
      simpa using across [] a u (by simpa using h) (by simpa using hv)
        (by simpa using hu) (by simpa using k)
    exact ⟨a,u,r,rfl,List.length_pos_iff.mpr e,List.length_pos_iff.mpr f,
      by simpa [Nat.add_comm] using hv,hu,k⟩
  · rw [←List.append_assoc] at h ⊢
    exact across _ _ _ h hv hu k
theorem undo (w : List R) (h : inner w.reverse) : inner w := by
  obtain ⟨a,u,b,e,x,y,z,t,k⟩ := h
  refine ⟨b.reverse,u.reverse,a.reverse,?_,?_,?_,?_,?_,?_⟩
  · simpa using congrArg List.reverse e
  · simpa using y
  · simpa using x
  · simpa [Nat.add_comm] using z
  · simpa using t
  · simpa [K,backward,reflect] using k
theorem forward (w : List R) (hw : solution w) (k r : Nat) (h : cut w false k r) :
    inner w := by
  obtain ⟨a,b,e⟩ := h
  have len := turn_length w false k
  have eq : turn w false k = w.drop k ++ w.take k := by simp [turn]
  have ans := suffix (w.take k) (w.drop k) ((turn w false k).take (w.length-r))
    ((turn w false k).drop (w.length-r)) (by simpa using hw)
    (by rw [List.take_append_drop,eq])
    (by rw [List.length_take,len];omega) (by rw [List.length_drop,len];omega) e
  simpa using ans
theorem internal (w : List R) (hw : solution w) : reducible w ↔ inner w := by
  rw [split_iff]
  constructor
  · rintro ⟨d,k,r,h⟩
    cases d with
    | false => exact forward _ hw _ _ h
    | true =>
      apply undo
      apply forward _ ((back w).mpr hw) k r
      simpa [cut,turn] using h
  · rintro ⟨a,u,b,rfl,x,y,z,t,k⟩
    refine ⟨false,(a++u).length,u.length,t,by simp;omega,?_⟩
    rw [show turn (a++u++b) false (a++u).length = b++(a++u) by
      simp only [turn,Bool.false_eq_true,ite_false,List.drop_left,List.take_left]]
    rw [← List.append_assoc,show (a++u++b).length-u.length = (b++a).length by
      simp only [List.length_append]; omega,List.drop_left]
    exact k
def middle (w : List R) (d : Nat × Nat) := (w.drop (d.1+1)).take (d.2-d.1-1)
noncomputable def flag (w : List R) (d : Nat × Nat) := decide (sign (K (middle w d)))
theorem canonical (w : List R) (hw : solution w) :
    (testList w.length).any (flag w) = true ↔ reducible w := by
  rw [List.any_eq_true,internal _ hw]
  constructor
  · rintro ⟨⟨i,j⟩,m,e⟩
    rw [exact_tests] at m
    unfold diagonal at m
    let r := w.drop (i+1)
    let n := j-i-1
    refine ⟨w.take (i+1),r.take n,r.drop n,?_,?_,?_,?_,?_,?_⟩
    · rw [List.append_assoc,List.take_append_drop]
      exact (List.take_append_drop _ _).symm
    · rw [List.length_take];omega
    · simp only [r,n,List.length_drop];omega
    · simp only [r,n,List.length_drop,List.length_take];omega
    · simp only [r,n,List.length_drop,List.length_take];omega
    · exact _root_.of_decide_eq_true e
  · rintro ⟨a,u,b,rfl,x,y,z,t,k⟩
    refine ⟨(a.length-1,a.length+u.length),?_,?_⟩
    · rw [exact_tests]
      simp only [diagonal,List.length_append];omega
    · simp only [flag,decide_eq_true_eq,middle,List.append_assoc,
        show a.length-1+1=a.length by omega,
        show a.length+u.length-(a.length-1)-1=u.length by omega,List.drop_left,List.take_left]
      exact k
open Strata
open scoped Fin.IntCast
variable {p : Nat} [NeZero p]
theorem cut_red (m : Nat) [NeZero m] (w : List Int) (d : Nat × Nat) :
    middle (red m w) d = red m (middle w d) := by
  simp [middle,red,List.map_drop,List.map_take]
theorem common_flag (odd : p%2=1) (w : List (Fin (2*p))) (d : Nat × Nat) :
    flag w d = (flag (splitWord p w).1 d && flag (splitWord p w).2 d) := by
  have eq (u : List Int) :
      flag (red (2*p) u) d = (flag (red 2 u) d && flag (red p u) d) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flag,Bool.and_eq_true,decide_eq_true_eq,cut_red,K,cast_matrix,liftMat,crt_sign odd]
  simpa only [splitWord,lift_red] using eq (integral w)
theorem whole_flag (odd : p%2=1) (n : Nat) (hn : 5≤n)
    (w : List (Fin (2*p))) (hw : w ∈ solutions (2*p) n) :
    hit (oc p w) =
      obstruct (testList n) (flag (splitWord p w).1) (flag (splitWord p w).2) := by
  obtain ⟨len,s⟩ := (sol_mem _ _ _).mp hw
  have h := (crt_solution odd (integral w)).mp (by rw [lift_red]; exact s)
  have a : solution (splitWord p w).2 := h.2
  have L : (splitWord p w).2.length=n := by simp [splitWord,integral,red,len]
  have b : rr (splitWord p w).1 = true := by
    apply _root_.decide_eq_true
    apply binary_reduces
    simpa [splitWord,red,integral,len] using hn
  have eq {m : Nat} [NeZero m] (v : List (Fin m)) (sv : solution v) (e : v.length=n) :
      (testList n).any (flag v) = rr v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [rr,decide_eq_true_eq,e] using canonical v sv
  unfold oc obstruct
  rw [b,Bool.true_and,eq _ a L,← funext (common_flag odd w),eq _ s len]
end Arcs
end
section
-- Labelled
open Cuts Sieve Arcs Diagonals Strata
open scoped Classical
namespace Labelled
variable {p : Nat} [NeZero p]
theorem mass {X : Type} (s : List X) (f : X → Bool) :
    ((s.filter f).length : Int) = total s (fun x => hit (f x)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.filter_cons]
    change _ = hit (f a) + total s _
    rw [← ih]
    cases f a <;> simp [hit] <;> omega
theorem eq_total {X : Type} (s : List X) (f g : X → Int)
    (e : ∀ x ∈ s, f x = g x) : total s f = total s g := by
  unfold total
  rw [List.map_congr_left e]
noncomputable def allow (p : Nat) [NeZero p] (n : Nat) (s : List (Nat × Nat)) :=
  total (solutions p n) (fun w => hit (s.all (flag w)))
theorem ordinary (n : Nat) (m : Nat) [NeZero m] :
    (((solutions m n).filter rr).length : Int) =
      total (subsets (testList n)) (fun s =>
        (if s=[] then 0 else -alt s)*allow m n s) := by
  have tail (d : List (Nat × Nat)) (hd : d.Nodup) (f : Nat × Nat → Bool) :
      total (subsets d) (fun s => (if s=[] then 0 else -alt s)*hit (s.all f)) =
        hit (d.any f) := by
    let l := subsets d
    have single : total l (fun s => hit (decide (s=[]))) = 1 := by
      have m : ([] : List (Nat × Nat)) ∈ l := (subset_spec _ _).mpr (by simp)
      have e : (l.filter (fun s => decide (s=[]))) = [[]] := by
        have nd := (subsets_nd d hd).filter (fun s => decide (s=[]))
        have h := (List.perm_ext_iff_of_nodup nd (show ([[]] : List (List (Nat × Nat))).Nodup by simp)).mpr
          (by intro s; simp;grind)
        simpa using h
      rw [← mass,e];rfl
    have key (s : List (Nat × Nat)) :
        (if s=[] then 0 else -alt s)*hit (s.all f) =
          1*hit (decide (s=[]))-1*(alt s*hit (s.all f)) := by
      by_cases e : s=[] <;> simp [e,alt,hit] <;> grind
    simp only [key,distribute,incExc]
    unfold l at single
    rw [single];grind
  rw [mass]
  unfold allow
  simp only [←scale]
  rw [swap]
  apply eq_total
  intro w hw
  obtain ⟨e,h⟩ := (sol_mem _ _ _).mp hw
  have he := canonical w h
  rw [e] at he
  rw [tail _ (no_repetition n)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [rr] using he.symm
theorem product (odd : p%2=1) (n : Nat) (hn : 5≤n) :
    (((solutions (2*p) n).filter (oc p)).length : Int) =
      total (solutions 2 n) (fun u => total (solutions p n) (fun v =>
        obstruct (testList n) (flag u) (flag v))) := by
  let f := fun z : List (Fin 2) × List (Fin p) => obstruct (testList n) (flag z.1) (flag z.2)
  rw [mass]
  have h := Mobius.sum_congr _ _ ((crt_perm odd n).map f)
  change total _ _ = total _ _ at h
  have e : total (solutions (2*p) n) (fun w => hit (oc p w)) =
      total ((solutions (2*p) n).map (splitWord p)) f := by
    simp only [total,List.map_map]
    congr 1
    exact List.map_congr_left (whole_flag odd n hn)
  rw [e,h,cart,Mobius.flat_total]
  simp [total,Function.comp_def,f]
theorem obstruction (odd : p%2=1) (n : Nat) (hn : 5≤n) :
    (((solutions (2*p) n).filter (oc p)).length : Int) =
      total (subsets (testList n)) (fun s =>
        -alt s*((solutions 2 n).length-allow 2 n s)*allow p n s) := by
  have h := weighted (testList n) ((solutions 2 n).map flag) ((solutions p n).map flag)
  have e {m : Nat} [NeZero m] (s : List (Nat × Nat)) :
      total ((solutions m n).map flag) (fun a => hit (s.all a)) = allow m n s := by
    simp [allow,total,Function.comp_def]
  have b (s : List (Nat × Nat)) :
      total ((solutions 2 n).map flag) (fun a => hit (s.all a)-1) =
        allow 2 n s-(solutions 2 n).length := by
    have g := distribute ((solutions 2 n).map flag) 1 1 (fun a => hit (s.all a)) (fun _ => 1)
    rw [e,Farey.entries,List.length_map] at g
    simpa using g
  rw [product odd n hn]
  simp only [e,b] at h
  have k : total (solutions 2 n) (fun u => total (solutions p n) (fun v =>
        obstruct (testList n) (flag u) (flag v))) =
      total ((solutions 2 n).map flag) (fun a => total ((solutions p n).map flag)
        (fun b => obstruct (testList n) a b)) := by
    simp [total,Function.comp_def]
  rw [k,h]
  apply eq_total
  intro s _
  grind
end Labelled
end
section
-- Totals
open Lean.Grind Cuts Sieve Farey
open scoped Classical
namespace Totals
variable {R : Type} [Field R]
def mat (v : Frame R) : Mat R := ⟨v.x.1,v.x.2,-v.u.1,-v.u.2⟩

theorem ok (v : Frame R) : oriented (mat v) := by
  have h := v.det
  simp only [oriented,bot,top,cross,mat] at *
  grind

theorem step_mat (v : Frame R) (x : R) :
    mat (stepV v x) = nextFrame (mat v) x := by
  simp only [mat,stepV,Cuts.flip,nextFrame,mul,step,Mat.mk.injEq]
  grind

def alphabet (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (alphabet l n).map (x :: ·))

omit [Field R] in
theorem expand (l : List R) (n : Nat) (f : List R → Int) :
    total (alphabet l (n+1)) f =
    total l (fun t => total (alphabet l n) (fun w => f (t::w))) := by
  rw [alphabet]
  generalize alphabet l n = r
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons,total,List.map_append,List.map_map,
      List.map_cons,List.sum_append,List.sum_cons,Function.comp_def] at *
    rw [ih]

noncomputable def paths (l : List R) (v : Frame R) (P : Mat R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (agrees (mul (M w) (mat v)) P)))

theorem paths_succ (l : List R) (v : Frame R) (P : Mat R) (n : Nat) :
    paths l v P (n+1) = total l (fun t => paths l (stepV v t) P n) := by
  unfold paths
  rw [expand]
  simp only [M,assoc,step_mat,nextFrame]

theorem paths_zero (l : List R) (v : Frame R) (P : Mat R) :
    paths l v P 0 = hit (decide (agrees (mat v) P)) := by
  have h : mul (M ([] : List R)) (mat v) = mat v := by
    simp only [mat,M,scalar,mul,Mat.mk.injEq]; grind
  simp only [paths,total,alphabet,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,h,Int.add_zero]

theorem last_step (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (v : Frame R) (P : Mat R) (hp : oriented P) :
    paths l v P 1 = hit (decide (same v.x (bot P))) := by
  rw [paths_succ]
  simp only [paths_zero,step_mat,agrees,next_bot,show top (mat v) = v.x from rfl]
  by_cases h : same v.x (bot P)
  · have a := (signed_edge v.x _ (top P) h).mpr (Or.inl hp)
    obtain ⟨y,hy⟩ := lift_one (mat v) (ok v) _ a
    rw [show hit (decide (same v.x (bot P))) = 1 from by simp [h,hit]]
    simp only [h,and_true]
    refine Farey.one l nd full (fun t => same (top (nextFrame (mat v) t)) (top P)) y ?_
    intro t
    exact ⟨fun k => unique_step _ (ok v) _ _ _ k hy,fun e => e.symm ▸ hy⟩
  · simp [h,hit,Farey.entries]

theorem words_walks (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (v w : Frame R) (P : Mat R) (hp : oriented P) (hw : w.x = bot P) (k : Nat) :
    paths l v P (k+2) = Mixing.walks (nb l) edge w k v := by
  induction k generalizing v with
  | zero =>
    rw [paths_succ]
    simp only [last_step l nd full _ P hp,← hw]
    simp only [Mixing.walks]
    rw [← Farey.single l nd full v w,Farey.mapped]
    rfl
  | succ k ih =>
    simp only [paths_succ l _ P (k+2),Mixing.walks,Farey.mapped,ih]

noncomputable def count (l : List R) (n : Nat) :=
  total (alphabet l n) (fun w => hit (decide (solution w)))

theorem anchored (l : List R) (n : Nat) (v : Frame R) :
    count l n = paths l v (mat v) n := by
  unfold count paths
  congr 1
  funext w
  simp only [twist_iff _ _ (ok v) (run_ok _ (ok v) _),path_twist w _ _ (ok v),solution,hit,decide_eq_true_eq]
  split <;> rename_i h
  · simpa using _root_.of_decide_eq_true h
  · simpa using fun a => h (_root_.decide_eq_true a)

theorem odd_counts (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) :
    let p : Int := l.length
    count l 3 = 2 ∧ count l 4 = 3*p-2 ∧ count l 5 = 2*p^2+2 ∧
    count l 6 = 2*p^3+p^2-2 ∧ count l 7 = 2*p^4+2*p^2+2 := by
  let v : Frame R := ⟨(1,0),(0,1),by simp only [cross]; grind⟩
  let w : Frame R := ⟨bot (mat v),top (mat v),ok v⟩
  have he : sign (cross v.x w.x) := by
    apply Or.inr
    simp only [v,w,bot,mat,cross]; grind
  have key (k : Nat) : count l (k+2) = Mixing.walks (nb l) edge w k v :=
    (anchored _ _ v).trans (words_walks l nd full v w _ (ok v) rfl k)
  rw [key 1,key 2,key 3,key 4,key 5]
  exact edge_totals l nd full odd v w he

end Totals
end
section
-- Distance
open Lean.Grind Cuts Farey Sieve Mixing
open scoped Classical
namespace Distance
variable {X : Type}
theorem add (l : List X) (f g : X → Int) :
    total l (fun x => f x+g x) = total l f+total l g := by
  induction l <;> simp only [total,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at * <;> grind
theorem const (l : List X) (a : Int) : total l (fun _ => a) = a*(l.length:Int) := by
  induction l <;> simp only [total,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,
    List.length_cons,List.length_nil,Int.natCast_succ,Int.natCast_zero] at * <;> grind
variable [BEq X]
theorem forms {N : X → List X} {e d : X → X → Bool} {p : Int} (h : Laws N e d p) (k : Nat) :
    ∃ a b c r : Int, ∀ x y, Mixing.walks N e y k x =
      a*hit (x==y)+b*hit (e x y)+c*hit (d x y)+r := by
  induction k with
  | zero => exact ⟨0,1,0,0,fun x y => by simp [Mixing.walks]⟩
  | succ k ih =>
    obtain ⟨a,b,c,r,q⟩ := ih
    refine ⟨b*p,a,-(2*b+c),2*b+c+r*p,?_⟩
    intro x y
    have u : total (N x) (fun z => hit (e z y))=p*hit (x==y)+2*(1-hit (d x y)) := h.common x y
    rw [Mixing.walks,show Mixing.walks N e y k = _ from funext fun z => q z y]
    dsimp only
    rw [add,add,add,scale,scale,scale,const,h.degree,h.single,h.lines,u]
    grind
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem invariant (x y x' y' : Frame R) (k : Nat)
    (i : (x==y)=(x'==y')) (a : edge x y=edge x' y') (b : line x y=line x' y') :
    Mixing.walks (nb l) edge y k x=Mixing.walks (nb l) edge y' k x' := by
  obtain ⟨_,_,_,_,q⟩ := forms (laws l nd full odd) k
  rw [q,q,i,a,b]
omit nd full odd in
theorem adjacent (x y : Frame R) (a : sign (cross x.x y.x)) :
    (x==y)=false ∧ edge x y=true ∧ line x y=false := by
  have b : ¬same x.x y.x := by
    simp only [sign,same,cross,Prod.ext_iff,Cuts.flip] at *
    grind
  have c : cross x.x y.x ≠ 0 := by unfold sign at a; grind
  change decide (same x.x y.x)=false ∧ _
  simp [b,edge,line,a,c]
def prev (v : Frame R) : Frame R :=
  ⟨Cuts.flip v.u,v.x,by have h:=v.det; simp only [Cuts.flip,cross] at *; grind⟩
theorem at_edge (x y : Frame R) (k : Nat) (a : sign (cross x.x y.x)) :
    Mixing.walks (nb l) edge y k x=Totals.count l (k+2) := by
  rw [Totals.anchored l (k+2) x,Totals.words_walks l nd full x (prev x) _ (Totals.ok x) rfl]
  have b : sign (cross x.x (prev x).x) := by
    have h:=x.det
    simp only [sign,prev,cross,Cuts.flip] at *
    grind
  obtain ⟨c,d,e⟩ := adjacent _ _ a
  obtain ⟨f,g,j⟩ := adjacent _ _ b
  exact invariant l nd full odd _ _ _ _ k (c.trans f.symm) (d.trans g.symm) (e.trans j.symm)
theorem same_start (x y v : Frame R) (k : Nat) (eq : same x.x y.x) :
    Mixing.walks (nb l) edge v k x=Mixing.walks (nb l) edge v k y := by
  apply invariant l nd full odd
  · change decide (same x.x v.x) = decide (same y.x v.x)
    have e : same x.x v.x ↔ same y.x v.x := by
      simp only [same,Prod.ext_iff,Cuts.flip] at *
      grind
    simp [e]
  · simp [edge,signed_edge _ _ _ eq]
  · have e : cross x.x v.x=0 ↔ cross y.x v.x=0 := by
      simp only [same,Prod.ext_iff,Cuts.flip,cross] at *
      grind
    simp [line,e]
end Distance
end
section
-- Splice
open Lean.Grind Cuts Farey Sieve Totals Distance
open scoped Classical
namespace Splice
variable {R : Type} [Field R]
def run (x : Frame R) : List R → Frame R
  | [] => x
  | t::ts => run (stepV x t) ts
theorem matrix (x : Frame R) (w : List R) :
    mat (run x w) = mul (M w) (mat x) := by
  induction w generalizing x with
  | nil => simp only [run,M,scalar,mul,mat,Mat.mk.injEq];grind
  | cons t ts ih => rw [run,ih,step_mat,M,assoc];rfl
theorem congr_total {A : Type} (l : List A) (f g : A → Int)
    (e : ∀ a ∈ l, f a=g a) : total l f=total l g :=
  congrArg List.sum (List.map_congr_left e)
variable (l : List R)
omit [Field R] in
theorem size (k : Nat) (w : List R) (a : w ∈ alphabet l k) : w.length=k := by
  induction k generalizing w with
  | zero => simp [alphabet] at a; simp [a]
  | succ k ih =>
    rw [alphabet] at a
    obtain ⟨x,_,b⟩ := List.mem_flatMap.mp a
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp b
    simp [ih y m]
omit [Field R] in
theorem split_sum (i j : Nat) (f : List R → Int) :
    total (alphabet l (i+j)) f =
    total (alphabet l i) (fun a => total (alphabet l j) (fun b => f (a++b))) := by
  induction i generalizing f with
  | zero => simp [alphabet,total]
  | succ i ih =>
    rw [Nat.succ_add,expand,expand l i]
    exact congr_total _ _ _ (fun t _ => ih (fun w => f (t::w)))
noncomputable def weigh (n : Nat) (f : List R → Int) :=
  total (alphabet l n) (fun w => f w*hit (decide (solution w)))
theorem split (x : Frame R) (i j : Nat) (f : Frame R → Int) :
    weigh l (i+j) (fun w => f (run x (w.take i))) =
    total (alphabet l i) (fun s => f (run x s)*paths l (run x s) (mat x) j) := by
  rw [weigh,split_sum]
  apply congr_total
  intro a m
  simp only [paths,←scale]
  apply congr_total
  intro b _
  have e := size l _ _ m
  rw [← e,List.take_left,matrix,←assoc,←concat]
  simp [twist_iff _ _ (ok x) (run_ok _ (ok x) _),path_twist _ _ _ (ok x),solution,hit,decide_eq_true_eq]
  split <;> rename_i h
  · simp [_root_.of_decide_eq_true h]
  · rw [ite_eq_right (fun a => h (_root_.decide_eq_true a)),Int.mul_zero]
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem ends (x y : Frame R) (k : Nat) :
    total (alphabet l (k+1)) (fun w => hit (run x w==y)) =
      Mixing.walks (nb l) edge y k x := by
  induction k generalizing x with
  | zero =>
    rw [expand]
    change _ = hit (edge x y)
    rw [←single l nd full,mapped]
    simp [alphabet,total,run]
  | succ k ih =>
    rw [expand]
    change _ = total (nb l x) (Mixing.walks (nb l) edge y k)
    rw [mapped]
    exact congr_total _ _ _ (fun t _ => ih (stepV x t))
variable (odd : (2:R)≠0)
include odd
theorem terminal (u z x : Frame R) (k : Nat) (h : same u.x z.x) :
    paths l u (mat x) (k+2)=paths l z (mat x) (k+2) := by
  rw [words_walks l nd full u (prev x) _ (ok x) rfl,
      words_walks l nd full z (prev x) _ (ok x) rfl]
  exact same_start l nd full odd _ _ _ _ h
theorem fixed (x z : Frame R) (a b : Nat) :
    weigh l (a+1+(b+2)) (fun w => hit (run x (w.take (a+1))==z)) =
    Mixing.walks (nb l) edge z a x*paths l z (mat x) (b+2) := by
  rw [split l x (a+1) (b+2) (fun u => hit (u==z)),←ends l nd full,Int.mul_comm,←scale]
  apply congr_total
  intro s _
  by_cases h : same (run x s).x z.x
  · rw [terminal l nd full odd _ z x b h,Int.mul_comm]
  · have t : (run x s==z)=false := decide_eq_false h
    simp [hit,t]
end Splice
end
section
-- ArcCounts
open Lean.Grind Cuts Farey Sieve Totals Distance Splice
open scoped Classical
namespace ArcCounts
variable {R : Type} [Field R] (l : List R)
def shift (w : List R) (i : Nat) := w.drop i ++ w.take i
theorem rotate (i n : Nat) (hi : i≤n) (f : List R → Int) :
    weigh l n (fun w => f (shift w i))=weigh l n f := by
  have e : n=i+(n-i) := by omega
  unfold weigh
  rw [e,split_sum,swap,show i+(n-i)=n-i+i by omega,split_sum]
  apply congr_total
  intro b _
  apply congr_total
  intro a ha
  have len := size l i a ha
  have r : solution (a++b) ↔ solution (b++a) := ⟨Arcs.rotate a b,Arcs.rotate b a⟩
  dsimp only
  rw [shift,←len,List.drop_left,List.take_left]
  simp only [hit,decide_eq_true_eq,r]
noncomputable def chord (x : Frame R) (i a : Nat) (w : List R) :=
  hit (edge x (run x ((shift w i).take a)))
noncomputable def back (x : Frame R) (i : Nat) (w : List R) :=
  hit (run x ((shift w i).take 2)==x)
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem first (x : Frame R) (a b : Nat) :
    weigh l (a+1+(b+2)) (fun w => hit (edge x (run x (w.take (a+1))))) =
      count l (a+2)*count l (b+3) := by
  have expand_edge (y : Frame R) :
      hit (edge x y)=total (nb l x) (fun z => hit (y==z)) := by
    rw [← single l nd full x y]
    apply congr_total
    intro z _
    have h : same z.x y.x ↔ same y.x z.x := by
      simp only [same,Cuts.flip,Prod.ext_iff]
      grind
    change hit (decide (same z.x y.x))=hit (decide (same y.x z.x))
    simp [hit,h]
  unfold weigh
  simp only [expand_edge,show ∀ (r : Int) (f : Frame R → Int),total (nb l x) f*r=
    total (nb l x) (fun z => f z*r) from fun r f => by
      rw [Int.mul_comm,←scale];exact congr_total _ _ _ (fun _ _ => Int.mul_comm _ _)]
  rw [swap,anchored l (b+3) x,paths_succ,←scale]
  rw [mapped]
  apply congr_total
  intro t _
  exact (fixed l nd full odd x (stepV x t) a b).trans (by
    rw [at_edge l nd full odd x _ _ (Or.inl (Farey.turn x t))])
theorem diagonal (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    weigh l (a+b) (chord x i a)=count l (a+1)*count l (b+1) := by
  unfold chord
  rw [rotate l i _ (by omega) (fun w => hit (edge x (run x (w.take a))))]
  obtain ⟨a,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ k, b=k+2 := ⟨b-2,by omega⟩
  exact first l nd full odd x a b
theorem excursion (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    weigh l n (back x i)=(l.length:Int)*count l (n-2) := by
  unfold back
  rw [rotate l i n (by omega) (fun w => hit (run x (w.take 2)==x))]
  obtain ⟨b,rfl⟩ : ∃ k, n=2+(k+2) := ⟨n-4,by omega⟩
  rw [fixed l nd full odd x x 1 b, (laws l nd full odd).common,
    show (x==x)=true from _root_.decide_eq_true (show same x.x x.x from Or.inl rfl),
    show line x x=true by simp [line,cross];grind,
    show 2+(b+2)-2=b+2 by omega,anchored _ _ x]
  simp [hit]
end ArcCounts
end
section
-- Around
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts
open scoped Classical
namespace Around
variable {R : Type} [Field R]
theorem append (x : Frame R) (u v : List R) :
    run x (u++v)=run (run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (stepV x a)
theorem entries (x : Frame R) (w : List R) :
    cross x.x (run x w).x= -(M w).b ∧ cross (run x w).x x.u=(M w).a := by
  have a := congrArg top (matrix x w)
  have h := x.det
  simp only [top,mat,mul,Prod.mk.injEq,cross] at *
  grind
theorem test (x : Frame R) (w : List R) :
    same (run x w).x x.x ↔ (M w).b=0 ∧ sign (M w).a := by
  have a := congrArg top (matrix x w)
  have h := x.det
  have b := entries x w
  simp only [same,sign,top,mat,mul,Prod.ext_iff,cross,Cuts.flip] at *
  grind
theorem independent (x y : Frame R) (w : List R) :
    edge x (run x w)=edge y (run y w) ∧
    (run x w==x)=(run y w==y) := by
  constructor
  · simp [edge,(entries x w).1,(entries y w).1]
  · change decide (same (run x w).x x.x) = decide (same (run y w).x y.x)
    simp [test]
def visit (x : Frame R) (w : List R) (i : Nat) := run x ((w++w).take i)
theorem adjacent (x : Frame R) (w : List R) (i : Nat) (h : i<2*w.length) :
    sign (cross (visit x w i).x (visit x w (i+1)).x) := by
  have a : i<(w++w).length := by simp;omega
  unfold visit
  rw [List.take_succ_eq_append_getElem a,append]
  exact Or.inl (Farey.turn _ _)
theorem period (x : Frame R) (w : List R) (sol : solution w) (i : Nat) (h : i≤w.length) :
    same (visit x w (w.length+i)).x (visit x w i).x := by
  unfold visit
  rw [List.take_append_of_le_length h,List.take_append,List.take_of_length_le (by omega),
      show w.length+i-w.length=i by omega]
  have e := congrArg top (matrix x (w++w.take i))
  have d := congrArg top (matrix x (w.take i))
  obtain ⟨s,b,c⟩ := sol
  rw [concat,c] at e
  simp only [top,same,sign,mat,mul,scalar,Prod.ext_iff,Cuts.flip] at *
  grind
theorem advance (x : Frame R) (w : List R) (i a : Nat) (hi : i≤w.length) (ha : a≤w.length) :
    visit x w (i+a)=run (visit x w i) ((shift w i).take a) := by
  unfold visit shift
  rw [List.take_add,append,List.drop_append_of_le_length hi,List.take_append,List.take_append,List.take_append]
  simp only [List.take_take,List.length_drop]
  rw [Nat.min_eq_left (show a-(w.length-i)≤i by omega)]
theorem interpretation (x : Frame R) (w : List R) (i a : Nat) (hi : i<w.length) (ha : a≤w.length) :
    edge (visit x w i) (visit x w (i+a))=edge x (run x ((shift w i).take a)) ∧
    (visit x w (i+a)==visit x w i)=(run x ((shift w i).take a)==x) := by
  rw [advance x w i a (by omega) ha]
  exact independent _ _ _
theorem forces (x : Frame R) (w : List R) (i : Nat) (hi : i<w.length) (h : 4≤w.length)
    (back : (visit x w (i+3)==visit x w (i+1))=true) :
    edge (visit x w i) (visit x w (i+3))=true ∧
    edge (visit x w (i+1)) (visit x w (i+4))=true := by
  have a : same (visit x w (i+3)).x (visit x w (i+1)).x := _root_.of_decide_eq_true back
  have b : same (visit x w (i+1)).x (visit x w (i+3)).x := by
    simp only [same,Cuts.flip,Prod.ext_iff] at *
    grind
  exact Farey.forces _ _ _ _ (adjacent x w i (by omega)) (adjacent x w (i+3) (by omega)) b
end Around
end
section
-- Sizes
open Lean.Grind Cuts Farey Sieve Totals Distance
namespace Sizes
def near (d e : Int) := -e ≤ d ∧ d ≤ e
def main (n : Nat) : Int := if n=4 then 3 else 2
def range (p X a T : Int) :=
  0<X ∧ 0<T ∧ X≤2*T ∧ T≤4*X ∧ near (p*(T-a*X)) (6*X)
theorem long (p X T : Int) (hp : 3≤p) (hx : 0<X)
    (lo : 2*(p-2)*(X*p) ≤ (p^2-1)*T)
    (hi : (p^2-1)*T ≤ 2*(p+2)*(X*p)) : range p X 2 T := by
  have square : 0≤(p-3)^2 := Int.pow_nonneg (by omega)
  have d : 0<p^2-1 := by grind
  have r := Int.mul_le_mul_of_nonneg_right (show 4*(p-2)*p≥p^2-1 by grind) (show X≥0 by omega)
  have s := Int.mul_le_mul_of_nonneg_right (show 2*(p+2)*p≤4*(p^2-1) by grind) (show X≥0 by omega)
  have a : X≤2*T := Int.le_of_mul_le_mul_left (by grind) d
  have b : T≤4*X := Int.le_of_mul_le_mul_left (by grind) d
  have c := Int.mul_le_mul_of_nonneg_right hp (show X≥0 by omega)
  refine ⟨hx,by omega,a,b,?_,?_⟩ <;> apply Int.le_of_mul_le_mul_left _ (show 0<p by omega) <;> grind
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem estimate (x : Frame R) (n : Nat) (hn : 3≤n) :
    range (l.length:Int) ((l.length:Int)^(n-3)) (main n) (count l n) := by
  have square : 0≤((l.length:Int)-3)^2 := Int.pow_nonneg (by omega)
  obtain ⟨a,b,c,_⟩ := odd_counts l nd full odd
  by_cases u : n=3
  · subst n
    rw [a]
    simp only [range,main,near,show 3-3=0 by decide,Int.pow_zero]
    grind
  by_cases v : n=4
  · subst n
    rw [b]
    simp only [range,main,near,show 4-3=1 by decide,Int.pow_one]
    grind
  by_cases w : n=5
  · subst n
    rw [c]
    simp only [range,main,near,show 5-3=2 by decide]
    grind
  obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
  have t := Farey.mixing l nd full odd hp k x (stepV x 0)
  dsimp only at t
  rw [at_edge l nd full odd _ _ _ (Or.inl (Farey.turn x 0)),Int.pow_succ _ (k+3)] at t
  rw [show k+6-3=k+3 by omega, main,ite_eq_right (by omega)]
  exact long _ _ _ hp (Int.pow_pos (by omega)) t.1 t.2
end Sizes
end
section
-- Errors
open Lean.Grind Cuts Farey Totals Sizes
namespace Errors
theorem two {p A B T X Y a b : Int} (hp : 3≤p)
    (s : Sizes.range p X a A) (t : Sizes.range p Y b B)
    (u : Sizes.range p (p*(X*Y)) 2 T) (ha : 2≤a) (ka : a≤3) :
    p*(A*B)≤32*T ∧ ∀ c : Int, 0≤c → c≤3 → a*b=2*c →
    near (p*(p*(A*B)-c*T)) (120*T) := by
  obtain ⟨hx,_,_,ax,al,ar⟩ := s
  obtain ⟨hy,hb,_,byy,bl,br⟩ := t
  obtain ⟨_,_,dt,_,tl,tr⟩ := u
  have h1 := Int.mul_le_mul_of_nonneg_right ax (Int.le_of_lt hb)
  have h2 := Int.mul_le_mul_of_nonneg_left byy (Int.le_of_lt hx)
  have bd : A*B≤16*(X*Y) := by grind
  have bd' := Int.mul_le_mul_of_nonneg_left bd (show 0≤p by omega)
  refine ⟨by grind,?_⟩
  intro c hc kc e
  have h3 := Int.mul_le_mul_of_nonneg_right al (Int.le_of_lt hb)
  have h4 := Int.mul_le_mul_of_nonneg_right ar (Int.le_of_lt hb)
  have h5 := Int.mul_le_mul_of_nonneg_left bl (Int.mul_nonneg (show 0≤a by omega) (Int.le_of_lt hx))
  have h6 := Int.mul_le_mul_of_nonneg_left br (Int.mul_nonneg (show 0≤a by omega) (Int.le_of_lt hx))
  have h7 := Int.mul_le_mul_of_nonneg_right ka (Int.mul_nonneg (Int.le_of_lt hx) (Int.le_of_lt hy))
  have h8 := congrArg (fun z => z*(X*Y)) e
  have d : near (p*(A*B-2*c*(X*Y))) (42*(X*Y)) := by
    have h : p*(A*B-2*c*(X*Y))=p*(A-a*X)*B+a*X*(p*(B-b*Y)) := by
      rw [←h8]
      simp only [Int.mul_sub,Int.mul_left_comm,Int.mul_comm] <;> omega
    rw [h]
    constructor <;> grind
  have h9 := Int.mul_le_mul_of_nonneg_left d.1 (show 0≤p by omega)
  have h10 := Int.mul_le_mul_of_nonneg_left d.2 (show 0≤p by omega)
  have h11 := Int.mul_le_mul_of_nonneg_left tl hc
  have h12 := Int.mul_le_mul_of_nonneg_left tr hc
  have h13 := Int.mul_le_mul_of_nonneg_right kc
    (Int.mul_nonneg (show 0≤p by omega) (Int.mul_nonneg (Int.le_of_lt hx) (Int.le_of_lt hy)))
  have h : p*(p*(A*B)-c*T)=p*(p*(A*B-2*c*(X*Y)))-c*(p*(T-2*(p*(X*Y)))) := by
    simp only [Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega
  rw [h]
  constructor <;> grind
theorem one {p A T X : Int} (hp : 3≤p) (s : Sizes.range p X 2 A)
    (u : Sizes.range p (X*p^2) 2 T) :
    p*(p*A)≤8*T ∧ near (p*(p*(p*A)-T)) (24*T) := by
  obtain ⟨_,_,_,a,b,c⟩ := s
  obtain ⟨_,_,d,_,e,f⟩ := u
  have h : 0≤p^2 := Int.pow_nonneg (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left a h
  have h2 := Int.mul_le_mul_of_nonneg_left b h
  have h3 := Int.mul_le_mul_of_nonneg_left c h
  exact ⟨by grind,by grind,by grind⟩
def coeff (a b : Nat) : Int := if a=3 ∨ b=3 then 3 else 2
theorem leading (a b : Nat) (le : 7≤a+b) :
    0≤coeff a b ∧ coeff a b≤3 ∧ main (a+1)*main (b+1)=2*coeff a b := by
  unfold main coeff
  split <;> split <;> split <;> omega
end Errors
end
section
-- Sample
open Lean.Grind Cuts Farey Sieve Totals Distance Splice ArcCounts Around
open scoped Classical
namespace Sample
variable {R : Type} [Field R] (l : List R)
noncomputable def population (n : Nat) := (alphabet l n).filter (fun w => decide (solution w))
noncomputable def number (n : Nat) (f : List R → Bool) : Int := ((population l n).filter f).length
noncomputable def E (x : Frame R) (i a : Nat) (w : List R) : Bool :=
  edge (visit x w i) (visit x w (i+a))
noncomputable def Y (x : Frame R) (i : Nat) (w : List R) : Bool :=
  visit x w (i+2)==visit x w i
omit [Field R] in
theorem no_repeats (nd : l.Nodup) (n : Nat) : (alphabet l n).Nodup := by
  induction n with
  | zero => simp [alphabet]
  | succ n ih =>
    have eq : alphabet l (n+1)=(Strata.cart l (alphabet l n)).map (fun e => e.1::e.2) := by
      rw [alphabet]
      simp only [Strata.cart,List.map_flatMap,List.map_map,Function.comp_def]
    rw [eq]
    apply Strata.nodup_map _ _ (Strata.cart_nd _ _ nd ih)
    rintro ⟨u,v⟩ _ ⟨x,y⟩ _ h
    simpa using h
omit [Field R] in
theorem complete (full : ∀ t, t ∈ l) (w : List R) : w ∈ alphabet l w.length := by
  induction w with
  | nil => simp [alphabet]
  | cons x w ih =>
    rw [List.length_cons,alphabet]
    exact List.mem_flatMap.mpr ⟨x,full x,List.mem_map.mpr ⟨w,ih,rfl⟩⟩
theorem sample (nd : l.Nodup) (full : ∀ t, t ∈ l) (n : Nat) :
    (population l n).Nodup ∧ ((population l n).length:Int)=count l n ∧
    ∀ w, w ∈ population l n ↔ w.length=n ∧ solution w := by
  unfold population count
  refine ⟨List.Nodup.sublist List.filter_sublist (no_repeats l nd n),?_,?_⟩
  · rw [Labelled.mass]
  intro w
  simp only [List.mem_filter,decide_eq_true_eq]
  exact and_congr_left' ⟨size l n w,fun e => e ▸ complete l full w⟩
theorem measure (n : Nat) (f : List R → Bool) :
    number l n f=weigh l n (fun w => hit (f w)) := by
  rw [number,population,List.filter_filter,weigh,Labelled.mass]
  apply congr_total
  intro w _
  unfold hit
  cases f w <;> simp
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem single (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    number l (a+b) (E x i a)=count l (a+1)*count l (b+1) := by
  rw [measure,←diagonal l nd full odd x i a b hi ha hb]
  apply congr_total
  intro w m
  have len := size l _ w m
  simp only [E,chord,(interpretation x w i a (by omega) (by omega)).1]
theorem returns (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    number l n (Y x i)=(l.length:Int)*count l (n-2) := by
  rw [measure,←excursion l nd full odd x i n hi hn]
  apply congr_total
  intro w m
  have len := size l _ w m
  simp only [Y,back,(interpretation x w i 2 (by omega) (by omega)).2]
end Sample
end
section
-- Single
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace Single
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem chord_rate (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 2≤a) (hb : 2≤b) :
    let p : Int := l.length
    let t := count l (a+b)
    let u := number l (a+b) (E x i a)
    u=count l (a+1)*count l (b+1) ∧ p*u≤32*t ∧
      (7≤a+b → near (p*(p*u-coeff a b*t)) (120*t)) := by
  dsimp only
  rw [Sample.single l nd full odd x i a b hi ha hb]
  by_cases four : a+b=4
  · have ea : a=2 := by omega
    have eb : b=2 := by omega
    subst a b
    have e := odd_counts l nd full odd
    rw [show 2+1=3 by decide,show 2+2=4 by decide,e.1,e.2.1]
    exact ⟨rfl,by omega,by omega⟩
  have s := estimate l nd full odd hp x (a+1) (by omega)
  have q := estimate l nd full odd hp x (b+1) (by omega)
  have t := estimate l nd full odd hp x (a+b) (by omega)
  rw [main,ite_eq_right (by omega),show a+b-3=(a+1-3+(b+1-3))+1 by omega,
      Int.pow_succ,Int.pow_add,Int.mul_comm _ (l.length:Int)] at t
  have h := Errors.two hp s q t (by unfold main;split <;> omega) (by unfold main;split <;> omega)
  refine ⟨rfl,h.1,?_⟩
  intro n
  have k := leading a b n
  exact h.2 _ k.1 k.2.1 k.2.2
theorem return_rate (x : Frame R) (i n : Nat) (hi : i<n) (hn : 4≤n) :
    let p : Int := l.length
    let t := count l n
    let u := number l n (Y x i)
    u=p*count l (n-2) ∧ (7≤n → p*u≤8*t ∧ near (p*(p*u-t)) (24*t)) := by
  dsimp only
  rw [returns l nd full odd x i n hi hn]
  refine ⟨rfl,?_⟩
  intro big
  have s := estimate l nd full odd hp x (n-2) (by omega)
  have q := estimate l nd full odd hp x n (by omega)
  rw [main,ite_eq_right (by omega)] at s
  rw [main,ite_eq_right (by omega),show n-3=n-2-3+2 by omega,Int.pow_add] at q
  exact Errors.one hp s q
omit hp in
theorem short (x : Frame R) (i : Nat) (hi : i<4) :
    number l 4 (Y x i)=(l.length:Int) ∧ count l 4=3*(l.length:Int)-2 := by
  rw [returns l nd full odd x i 4 hi (by decide)]
  have eq : count l 2=1 := by
    have a := Distance.at_edge l nd full odd x (stepV x 0) 0 (Or.inl (Farey.turn x 0))
    rw [← a]
    simp [Mixing.walks,hit,(Distance.adjacent _ _ (Or.inl (Farey.turn x 0))).2.1]
  exact ⟨by rw [show 4-2=2 by decide,eq,Int.mul_one],(odd_counts l nd full odd).2.1⟩
theorem original (x : Frame R) :
    let p : Int := l.length
    (∀ n : Nat, 3≤n → (population l n).Nodup ∧ ((population l n).length:Int)=count l n ∧
      (∀ w, w ∈ population l n ↔ w.length=n ∧ solution w) ∧
      Sizes.range p (p^(n-3)) (main n) (count l n)) ∧
    (∀ i a b : Nat, i<a+b → 2≤a → 2≤b →
      let u := number l (a+b) (E x i a)
      let t := count l (a+b)
      u=count l (a+1)*count l (b+1) ∧ p*u≤32*t ∧
      (7≤a+b → near (p*(p*u-coeff a b*t)) (120*t))) ∧
    (∀ i n : Nat, i<n → 4≤n →
      let u := number l n (Y x i)
      let t := count l n
      u=p*count l (n-2) ∧ (7≤n → p*u≤8*t ∧ near (p*(p*u-t)) (24*t))) ∧
    (∀ i : Nat, i<4 → number l 4 (Y x i)=p ∧ count l 4=3*p-2) ∧
    ∀ w : List R, solution w → 4≤w.length → ∀ i : Nat, i<w.length →
      same (visit x w (w.length+i)).x (visit x w i).x ∧
      (Y x (i+1) w=true → E x i 3 w=true ∧ E x (i+1) 3 w=true) := by
  refine ⟨?_,chord_rate l nd full odd hp x,return_rate l nd full odd hp x,short l nd full odd x,?_⟩
  · intro n h
    obtain ⟨a,b,c⟩ := sample l nd full n
    exact ⟨a,b,c,estimate l nd full odd hp x n h⟩
  · intro w sw hw i hi
    exact ⟨period x w sw i (by omega),Around.forces x w i hi hw⟩
end Single
end
section
-- WalkSample
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Sizes Errors
namespace WalkSample
variable {R : Type} [Field R]
theorem positions (x : Frame R) (w : List R) (z : List (R × R))
    (f : follows (mat x) w z) (i : Nat) (hi : i<z.length) :
    same (run x (w.take (i+1))).x z[i] := by
  induction w generalizing x z i with
  | nil =>
    cases z with
    | nil => simp at hi
    | cons => contradiction
  | cons t w ih =>
    cases z with
    | nil => simp at hi
    | cons u z =>
      rw [follows,←step_mat] at f
      cases i with
      | zero => exact f.1
      | succ i =>
        rw [List.getElem_cons_succ,List.take_succ_cons,run]
        exact ih (stepV x t) z f.2 i (by simpa using hi)
theorem arbitrary (v u : R × R) (e : sign (cross v u)) :
    ∃ x : Frame R, x.x=u ∧ same (bot (mat x)) v := by
  rcases e with a|b
  · refine ⟨⟨u,Cuts.flip v,?_⟩,rfl,Or.inl ?_⟩
    · simp only [cross,Cuts.flip] at *;grind
    · simp only [bot,mat,Cuts.flip,Prod.ext_iff];grind
  · refine ⟨⟨u,v,?_⟩,rfl,Or.inr rfl⟩
    simp only [cross] at *;grind
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) (n : Nat) :
    (∀ w ∈ population l n, ∃ z, follows (mat x) w z ∧ closed (mat x) z ∧ z.length=n ∧
        ∀ t, follows (mat x) w t ↔ Cuts.equiv z t) ∧
    (∀ z, closed (mat x) z → z.length=n →
        ∃ w ∈ population l n, follows (mat x) w z ∧
          (∀ v, follows (mat x) v z → w=v) ∧
          (∀ i : Nat, ∀ h : i<z.length, same (visit x w (i+1)).x z[i])) ∧
    (∀ u v : R × R, sign (cross u v) → ∃ y : Frame R, y.x=v ∧ same (bot (mat y)) u) ∧
    ∀ y : Frame R, ∀ w ∈ population l n, ∀ i a : Nat, i<n → a≤n →
      E x i a w=E y i a w ∧
      (visit x w (i+a)==visit x w i)=(visit y w (i+a)==visit y w i) := by
  have mem := (sample l nd full n).2.2
  refine ⟨?_,?_,arbitrary,?_⟩
  · intro w m
    obtain ⟨h,s⟩ := (mem w).mp m
    obtain ⟨z,f,c,q,t⟩ := word_walk _ (ok x) w s
    exact ⟨z,f,c,q.symm.trans h,t⟩
  · intro z c h
    obtain ⟨w,f,s,r,u⟩ := closed_lift _ (ok x) z c
    refine ⟨w,(mem w).mpr ⟨r.trans h,s⟩,f,u,?_⟩
    intro i hi
    rw [visit,List.take_append_of_le_length (by omega)]
    exact positions x w z f i hi
  · intro y w m i a hi ha
    have h := ((mem w).mp m).1
    have d := interpretation x w i a (by omega) (by omega)
    have b := interpretation y w i a (by omega) (by omega)
    have t := independent x y ((ArcCounts.shift w i).take a)
    exact ⟨d.1.trans (t.1.trans b.1.symm),d.2.trans (t.2.trans b.2.symm)⟩
theorem upper (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (k : Nat) (x y : Frame R) :
    0 ≤ Mixing.walks (nb l) edge y (k+2) x ∧
    Mixing.walks (nb l) edge y (k+2) x ≤ 3*(l.length:Int)^(k+1) := by
  have g := laws l nd full odd
  induction k generalizing x with
  | zero =>
    rw [Mixing.three g]
    cases edge x y <;> cases line x y <;> simp [hit,Int.pow_one] <;> omega
  | succ k ih =>
    have a := Mixing.bounds (nb l x) (Mixing.walks (nb l) edge y (k+2))
      0 (3*(l.length:Int)^(k+1)) 1 (fun z => by simpa using ih z)
    rw [g.degree] at a
    change 0 ≤ total (nb l x) _ ∧ total (nb l x) _ ≤ _
    rw [Int.pow_succ]
    simpa [Int.mul_assoc] using a
end WalkSample
end
section
-- Segment
open Lean.Grind Cuts Farey Sieve Totals Distance Splice Around
open scoped Classical
namespace Segment
variable {R : Type} [Field R] (l : List R)
def stepSum (x : Frame R) (i : Nat) (f : Frame R → Int) :=
  total (alphabet l i) (fun w => f (run x w))
theorem combine (x : Frame R) (a b : Nat) (f : Frame R → Int) :
    stepSum l x (a+b) f=stepSum l x a (fun z => stepSum l z b f) := by
  simp only [stepSum,split_sum l a b,Around.append]
theorem closing (x y : Frame R) (a b : Nat) :
    stepSum l x a (fun z => paths l z (mat y) b)=paths l x (mat y) (a+b) := by
  simp only [stepSum,paths,split_sum l a b,matrix,concat,assoc]
theorem extract (x : Frame R) (i : Nat) (c : Int) (f : Frame R → Int) :
    stepSum l x i (fun z => c*f z)=c*stepSum l x i f := by
  exact scale _ c (fun w => f (run x w))
theorem zero (x : Frame R) (f : Frame R → Int) : stepSum l x 0 f=f x := by
  simp [stepSum,alphabet,total,run]
theorem one (x : Frame R) (f : Frame R → Int) : stepSum l x 1 f=total (nb l x) f := by
  rw [stepSum,expand,mapped]
  simp [alphabet,total,run]
noncomputable def gate (ret : Bool) (x z : Frame R) :=
  if ret then z==x else edge x z
def width (ret : Bool) : Nat := if ret then 0 else 1
noncomputable def factor (ret : Bool) (a : Nat) : Int :=
  if ret then l.length else count l (a+1)
noncomputable def restricted (x : Frame R) (a : Nat) (ret : Bool) (f : Frame R → Int) :=
  stepSum l x a (fun z => hit (gate ret x z)*f z)
def stable (f : Frame R → Int) := ∀ x y, same x.x y.x → f x=f y
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem stable_tail (y : Frame R) (k : Nat) (hk : 1≤k) :
    stable (fun z => paths l z (mat y) k) := by
  intro x z h
  dsimp only
  by_cases u : k=1
  · subst k
    rw [last_step l nd full _ _ (ok y),last_step l nd full _ _ (ok y)]
    have e : same x.x (bot (mat y)) ↔ same z.x (bot (mat y)) := by
      simp only [same,Cuts.flip,Prod.ext_iff] at *
      grind
    simp [e]
  obtain ⟨a,rfl⟩ : ∃ a, k=a+2 := ⟨k-2,by omega⟩
  exact terminal l nd full odd _ _ _ _ h
omit odd in
theorem through (x y : Frame R) (k : Nat) (f : Frame R → Int) (hf : stable f) :
    stepSum l x (k+1) (fun z => hit (z==y)*f z)=Mixing.walks (nb l) edge y k x*f y := by
  rw [stepSum,←ends l nd full,Int.mul_comm,←scale]
  apply congr_total
  intro w _
  by_cases h : same (run x w).x y.x
  · rw [hf _ y h,Int.mul_comm]
  · have t : (run x w==y)=false := decide_eq_false h
    simp [t,hit]
theorem remove_arc (x : Frame R) (k : Nat) (f : Frame R → Int) (hf : stable f) :
    restricted l x (k+1) false f=count l (k+2)*stepSum l x 1 f := by
  have e (y : Frame R) :
      hit (edge x y)=total (nb l x) (fun z => hit (y==z)) := by
    rw [←single l nd full x y]
    apply congr_total
    intro z _
    have h : same z.x y.x ↔ same y.x z.x := by
      simp only [same,Cuts.flip,Prod.ext_iff]
      grind
    change hit (decide (same z.x y.x))=hit (decide (same y.x z.x))
    simp [hit,h]
  rw [restricted,stepSum,one]
  simp only [gate,Bool.false_eq_true,↓reduceIte,e,
    show ∀ (r : Int) (f : Frame R → Int),total (nb l x) f*r=
      total (nb l x) (fun z => f z*r) from fun r g => by
        rw [Int.mul_comm,←scale];exact congr_total _ _ _ (fun _ _ => Int.mul_comm _ _)]
  rw [swap,←scale,mapped,mapped]
  apply congr_total
  intro t _
  exact (through l nd full x (stepV x t) k f hf).trans (by
    rw [at_edge l nd full odd _ _ _ (Or.inl (Farey.turn x t))])
theorem collapse (x : Frame R) (a : Nat) (ret : Bool) (f : Frame R → Int) (hf : stable f)
    (ha : 2≤a) (hret : ret=true → a=2) :
    restricted l x a ret f=factor l ret a*stepSum l x (width ret) f := by
  cases ret with
  | false =>
    obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
    exact remove_arc l nd full odd x k f hf
  | true =>
    rw [hret rfl]
    change stepSum l x (1+1) (fun z => hit (z==x)*f z)=(l.length:Int)*stepSum l x 0 f
    rw [through l nd full x x 1 f hf,zero,(laws l nd full odd).common,
      show (x==x)=true from _root_.decide_eq_true (show same x.x x.x from Or.inl rfl),
      show line x x=true by simp [line,cross];grind]
    simp [hit]
end Segment
end
section
-- Gluing
open Lean.Grind Cuts Farey Sieve Totals Distance Splice Around Segment
open scoped Classical
namespace Gluing
variable {R : Type} [Field R] (l : List R)
noncomputable def check (x : Frame R) (r : Bool) (a i : Nat) (w : List R) :=
  gate r (visit x w i) (visit x w (i+a))
noncomputable def pair (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) :=
  check x r a i w && check x s b (i+(a+j)) w
noncomputable def front (x : Frame R) (r s : Bool) (a j b : Nat) (w : List R) :=
  hit (gate r x (run x (w.take a))) *
    hit (gate s (run x (w.take (a+j))) (run x (w.take (a+j+b))))
theorem unfold_pair (x : Frame R) (r s : Bool) (a j b : Nat) (u v z w : List R)
    (hu : u.length=a) (hv : v.length=j) (hz : z.length=b) :
    front x r s a j b (u++(v++(z++w))) =
      hit (gate r x (run x u)) * hit (gate s (run (run x u) v) (run (run (run x u) v) z)) := by
  subst a j b
  have q (u v : List R) : (u++v).take u.length=u := List.take_left
  simp only [front,List.take_add,←List.drop_drop,List.drop_left,q,Around.append]
theorem raw (x : Frame R) (r s : Bool) (a j b k : Nat) :
    weigh l (a+j+b+k) (front x r s a j b) =
      restricted l x a r (fun y => stepSum l y j (fun z =>
        restricted l z b s (fun v => paths l v (mat x) k))) := by
  rw [weigh,show a+j+b+k=a+(j+(b+k)) by omega,split_sum]
  unfold restricted stepSum
  apply congr_total
  intro u mu
  have hu := size l _ u mu
  try dsimp only
  rw [split_sum,←scale]
  apply congr_total
  intro v mv
  have hv := size l _ v mv
  try dsimp only
  rw [split_sum,←scale]
  apply congr_total
  intro z mz
  have hz := size l _ z mz
  try dsimp only
  rw [paths,←scale,←scale]
  apply congr_total
  intro w _
  try dsimp only
  rw [unfold_pair x r s a j b u v z w hu hv hz,←Around.append,←Around.append,matrix,←assoc,←concat]
  simp only [List.append_assoc,twist_iff _ _ (ok x) (run_ok _ (ok x) _),path_twist _ _ _ (ok x),
    solution,hit,decide_eq_true_eq,Int.mul_assoc]
  split <;> split <;> split <;> grind
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem count_pair (x : Frame R) (r s : Bool) (a j b k : Nat)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) (ar : r=true → a=2) (bs : s=true → b=2) :
    weigh l (a+j+b+k) (front x r s a j b) =
      factor l r a*(factor l s b*count l (width r+(j+(width s+k)))) := by
  have inner (z : Frame R) :
      restricted l z b s (fun v => paths l v (mat x) k)=
      factor l s b*paths l z (mat x) (width s+k) := by
    rw [collapse l nd full odd z b s _ (stable_tail l nd full odd x k hk) hb bs,closing]
  rw [raw]
  simp only [inner,extract,closing]
  have st : stable (fun z => factor l s b * paths l z (mat x) (j+(width s+k))) :=
    fun u v h => congrArg (factor l s b * ·) (stable_tail l nd full odd x _ (by omega) u v h)
  rw [collapse l nd full odd _ _ _ _ st ha ar,extract,closing,←anchored]
end Gluing
end
section
-- PairCounts
open Lean.Grind Cuts Farey Sieve Totals Splice Around ArcCounts Sample Segment Gluing
namespace PairCounts
variable {R : Type} [Field R]
theorem along (r : Bool) (x y : Frame R) (w : List R) :
    gate r x (run x w)=gate r y (run y w) := by
  have e := independent x y w
  simp only [gate,e.1,e.2]
theorem endpoints (r : Bool) (x y : Frame R) (w : List R) (a b : Nat) :
    gate r (run x (w.take a)) (run x (w.take (a+b))) =
      gate r (run y (w.take a)) (run y (w.take (a+b))) := by
  rw [List.take_add,Around.append,Around.append,along r _ (run y (w.take a))]
theorem rebase (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R)
    (hi : i<w.length) (h : a+j+b≤w.length) :
    hit (pair x r s a j b i w)=front x r s a j b (shift w i) := by
  have e (u v : Bool) : hit (u && v)=hit u * hit v := by cases u <;> cases v <;> rfl
  rw [pair,e,check,check,show i+(a+j)+b=i+(a+j+b) by omega,
    advance x w i a (by omega) (by omega),advance x w i (a+j) (by omega) (by omega),
    advance x w i (a+j+b) (by omega) h,along r _ x,endpoints s _ x]
  rfl
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem exact_count (x : Frame R) (r s : Bool) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k)
    (ar : r=true → a=2) (bs : s=true → b=2) :
    number l (a+j+b+k) (pair x r s a j b i) =
      factor l r a*(factor l s b*count l (width r+(j+(width s+k)))) := by
  rw [Sample.measure,←count_pair l nd full odd x r s a j b k ha hb hk ar bs,
      ←rotate l i _ (Nat.le_of_lt hi) (front x r s a j b)]
  apply congr_total
  intro w m
  have e := size l _ w m
  dsimp only
  rw [rebase x r s a j b i w (by omega) (by omega)]
theorem three_faces (x : Frame R) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    number l (a+j+b+k) (fun w => E x i a w && E x (i+(a+j)) b w) =
      count l (a+1)*(count l (b+1)*count l (j+k+2)) := by
  have e := exact_count l nd full odd x false false i a j b k hi ha hb hk (by simp) (by simp)
  simp only [width,factor,Bool.false_eq_true,↓reduceIte,show 1+(j+(1+k))=j+k+2 by omega] at e
  exact e
theorem one_return (x : Frame R) (i j b k : Nat)
    (hi : i<2+j+b+k) (hb : 2≤b) (hk : 1≤k) :
    number l (2+j+b+k) (fun w => Y x i w && E x (i+(2+j)) b w) =
      (l.length:Int)*(count l (b+1)*count l (j+k+1)) := by
  have e := exact_count l nd full odd x true false i 2 j b k hi (by decide) hb hk (by simp) (by simp)
  simp only [width,factor,Bool.false_eq_true,↓reduceIte,show 0+(j+(1+k))=j+k+1 by omega] at e
  exact e
theorem two_returns (x : Frame R) (i j k : Nat)
    (hi : i<2+j+2+k) (hk : 1≤k) :
    number l (2+j+2+k) (fun w => Y x i w && Y x (i+(2+j)) w) =
      (l.length:Int)*((l.length:Int)*count l (j+k)) := by
  have e := exact_count l nd full odd x true true i 2 j 2 k hi (by decide) (by decide) hk (by simp) (by simp)
  simp only [width,factor,↓reduceIte,Nat.zero_add] at e
  exact e
end PairCounts
end
section
-- Separated
open Lean.Grind Cuts Farey Sieve Totals Splice Around Sample Segment Gluing
namespace Separated
theorem product {p A B C : Int} {a b c : Nat}
    (ea : 0<A ∧ A≤4*p^a) (eb : 0<B ∧ B≤4*p^b) (ec : 0<C ∧ C≤4*p^c) :
    A*(B*C)≤64*p^(a+(b+c)) := by
  have bc := Int.mul_le_mul eb.2 ec.2 (Int.le_of_lt ec.1) (by omega)
  have d := Int.mul_le_mul ea.2 bc (Int.le_of_lt (Int.mul_pos eb.1 ec.1)) (by omega)
  rw [Int.pow_add,Int.pow_add]
  apply Int.le_trans d
  grind
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem factor_size (x : Frame R) (a : Nat) (r : Bool) (ha : 2≤a) (h : r=true → a=2) :
    0<factor l r a ∧ factor l r a≤4*(l.length:Int)^(a-width r-1) := by
  cases r with
  | false =>
    have e := Sizes.estimate l nd full odd hp x (a+1) (by omega)
    rw [show a+1-3=a-width false-1 by unfold width;simp;omega] at e
    exact ⟨e.2.1,e.2.2.2.1⟩
  | true =>
    rw [h rfl]
    change 0<(l.length:Int) ∧ (l.length:Int)≤4*(l.length:Int)^1
    rw [Int.pow_one];omega
theorem bound (x : Frame R) (r s : Bool) (i a j b k : Nat)
    (hi : i<a+j+b+k) (ha : 2≤a) (hb : 2≤b) (hk : 1≤k)
    (ar : r=true → a=2) (bs : s=true → b=2)
    (gap : 3≤width r+(j+(width s+k))) :
    (l.length:Int)^2*number l (a+j+b+k) (pair x r s a j b i)≤128*count l (a+j+b+k) := by
  let p : Int := l.length
  let c := width r+(j+(width s+k))
  have e := Sizes.estimate l nd full odd hp x c gap
  have d := Sizes.estimate l nd full odd hp x (a+j+b+k) (by omega)
  have f := product
    (factor_size l nd full odd hp x a r ha ar)
    (factor_size l nd full odd hp x b s hb bs)
    (show 0<count l c ∧ count l c≤4*p^(c-3) from ⟨e.2.1,e.2.2.2.1⟩)
  have eq : 2+(a-width r-1+(b-width s-1+(c-3)))=a+j+b+k-3 := by
    have r1 : width r≤1 := by cases r <;> decide
    have s1 : width s≤1 := by cases s <;> decide
    unfold c
    omega
  have g := Int.mul_le_mul_of_nonneg_left f (show 0≤p^2 from Int.pow_nonneg (by unfold p;omega))
  rw [Int.mul_left_comm (p^2) 64,←Int.pow_add,eq] at g
  rw [PairCounts.exact_count l nd full odd x r s i a j b k hi ha hb hk ar bs]
  have h := d.2.2.1
  unfold c p at g
  omega
end Separated
end
section
-- Crossing
open Lean.Grind Cuts Farey Sieve Totals Splice Around ArcCounts Sample Segment
open scoped Classical
namespace Crossing
variable {R : Type} [Field R] (l : List R)
noncomputable def events (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) :=
  Gluing.check x r (a+j) i w && Gluing.check x s (j+b) (i+a) w
noncomputable def front (x : Frame R) (r s : Bool) (a j b : Nat) (w : List R) :=
  hit (gate r x (run x (w.take (a+j)))) *
    hit (gate s (run x (w.take a)) (run x (w.take (a+j+b))))
theorem unfold_pair (x : Frame R) (r s : Bool) (a j b : Nat) (u v z w : List R)
    (hu : u.length=a) (hv : v.length=j) (hz : z.length=b) :
    front x r s a j b (u++(v++(z++w))) =
      hit (gate r x (run (run x u) v)) * hit (gate s (run x u) (run (run (run x u) v) z)) := by
  subst a j b
  have q (u v : List R) : (u++v).take u.length=u := List.take_left
  simp only [front,List.take_add,←List.drop_drop,List.drop_left,q,Around.append]
theorem raw (x : Frame R) (r s : Bool) (a j b k : Nat) :
    weigh l (a+j+b+k) (front x r s a j b) =
      stepSum l x a (fun y => stepSum l y j (fun z =>
        hit (gate r x z) * stepSum l z b (fun v => hit (gate s y v)*paths l v (mat x) k))) := by
  rw [weigh,show a+j+b+k=a+(j+(b+k)) by omega,split_sum]
  unfold stepSum
  apply congr_total
  intro u mu
  have hu := size l _ u mu
  try dsimp only
  rw [split_sum]
  apply congr_total
  intro v mv
  have hv := size l _ v mv
  try dsimp only
  rw [split_sum,←scale]
  apply congr_total
  intro z mz
  have hz := size l _ z mz
  try dsimp only
  rw [paths,←scale,←scale]
  apply congr_total
  intro w _
  try dsimp only
  rw [unfold_pair x r s a j b u v z w hu hv hz,←Around.append,←Around.append,matrix,←assoc,←concat]
  simp only [List.append_assoc,twist_iff _ _ (ok x) (run_ok _ (ok x) _),path_twist _ _ _ (ok x),
    solution,hit,decide_eq_true_eq,Int.mul_assoc]
  split <;> split <;> split <;> grind
theorem rebase (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R)
    (hi : i<w.length) (h : a+j+b≤w.length) :
    hit (events x r s a j b i w)=front x r s a j b (shift w i) := by
  have e (u v : Bool) : hit (u && v)=hit u * hit v := by cases u <;> cases v <;> rfl
  rw [events,e,Gluing.check,Gluing.check,show i+a+(j+b)=i+(a+j+b) by omega,
    advance x w i a (by omega) (by omega),advance x w i (a+j) (by omega) (by omega),
    advance x w i (a+j+b) (by omega) h,PairCounts.along r _ x,
    Nat.add_assoc a j b,PairCounts.endpoints s _ x]
  unfold front
  rw [Nat.add_assoc a j b]
theorem read (x : Frame R) (r s : Bool) (a j b k i : Nat) (hi : i<a+j+b+k) :
    number l (a+j+b+k) (events x r s a j b i) =
      stepSum l x a (fun y => stepSum l y j (fun z =>
        hit (gate r x z) * stepSum l z b (fun v => hit (gate s y v)*paths l v (mat x) k))) := by
  rw [Sample.measure,←raw,←rotate l i _ (Nat.le_of_lt hi) (front x r s a j b)]
  apply congr_total
  intro w m
  have e := size l _ w m
  dsimp only
  rw [rebase x r s a j b i w (by omega) (by omega)]
end Crossing
end
section
-- Transport
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment
open scoped Classical
namespace Transport
variable {R : Type} [Field R]
theorem symm (x y : Frame R) : (x==y)=(y==x) := by
  have h : same x.x y.x ↔ same y.x x.x := by
    simp only [same,Cuts.flip,Prod.ext_iff]
    grind
  change decide (same x.x y.x)=decide (same y.x x.x)
  simp [h]
theorem swapped (x y : Frame R) : edge x y=edge y x := by
  have h : sign (cross x.x y.x) ↔ sign (cross y.x x.x) := by
    simp only [cross,sign];grind
  simp [edge,h]
theorem respect (r : Bool) (x y z : Frame R) (h : same y.x z.x) :
    gate r x y=gate r x z := by
  have b : (y==x)=(z==x) := by
    have e : same y.x x.x ↔ same z.x x.x := by
      simp only [same,Prod.ext_iff,Cuts.flip] at *
      grind
    change decide (same y.x x.x)=decide (same z.x x.x)
    simp [e]
  have a : edge x y=edge x z := by
    rw [swapped x y,swapped x z]
    simp [edge,signed_edge _ _ _ h]
  simp [gate,a,b]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem move (x y : Frame R) (h : same x.x y.x) (f : Frame R → Int) (hf : stable f) :
    total (nb l x) f = total (nb l y) (fun v =>
      total (nb l x) (fun u => hit (u==v)*f v)) := by
  rw [swap]
  apply congr_total
  intro u mu
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mu
  have a : edge y (stepV x t)=true := by
    have e : sign (cross y.x (stepV x t).x) :=
      (signed_edge x.x y.x _ h).mp (Or.inl (Farey.turn _ _))
    simp [edge,e]
  have e : total (nb l y) (fun v => hit (v==stepV x t))=1 := by
    rw [single l nd full,a];rfl
  change _=total (nb l y) _
  calc
    _ = f (stepV x t)*total (nb l y) (fun v => hit (v==stepV x t)) := by rw [e,Int.mul_one]
    _ = _ := by
      rw [←scale]
      apply congr_total
      intro v _
      rw [symm (stepV x t) v]
      by_cases k : same v.x (stepV x t).x
      · rw [hf _ _ k,Int.mul_comm]
      · have b : (v==stepV x t)=false := decide_eq_false k
        simp [hit,b]
theorem stable_one (f : Frame R → Int) (hf : stable f) :
    stable (fun x => total (nb l x) f) := by
  intro x y h
  dsimp only
  rw [move l nd full x y h f hf]
  apply congr_total
  intro v m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  have a : edge x (stepV y t)=true := by
    have e : sign (cross x.x (stepV y t).x) :=
      (signed_edge x.x y.x _ h).mpr (Or.inl (Farey.turn _ _))
    simp [edge,e]
  simp only [Int.mul_comm _ (f (stepV y t)),scale,Farey.single l nd full,a]
  simp [hit]
theorem stable_steps (a : Nat) (f : Frame R → Int) (hf : stable f) :
    stable (fun x => stepSum l x a f) := by
  induction a with
  | zero => simp only [zero];exact hf
  | succ a ih =>
    have e (x : Frame R) : stepSum l x (a+1) f =
        total (nb l x) (fun y => stepSum l y a f) := by
      rw [Nat.add_comm,combine,Segment.one]
    simp only [e]
    exact stable_one l nd full _ ih
end Transport
end
section
-- Insertion
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Insertion
variable {R : Type} [Field R] (l : List R)
theorem exchange (x : Frame R) (a : Nat) (L : List (Frame R)) (f : Frame R → Frame R → Int)
    (g : Frame R → Int) :
    total L (fun y => stepSum l x a (fun v => f y v * g v)) =
    stepSum l x a (fun v => total L (fun y => f y v)*g v) := by
  unfold stepSum
  rw [swap]
  apply congr_total
  intro w _
  dsimp only
  rw [Int.mul_comm _ (g _),←scale]
  exact congr_total _ _ _ (fun _ _ => Int.mul_comm _ _)
noncomputable def choices (r : Bool) (x z : Frame R) :=
  total (nb l x) (fun y => hit (gate r y z))
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem formula (s : Bool) (x : Frame R) (i a k : Nat) (hi : i<2+a+k) (hk : 1≤k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) =
      stepSum l x a (fun v => choices l s x v*paths l v (mat x) k) := by
  have e := Crossing.read l x true s 1 1 a k i hi
  rw [e,Segment.one]
  refine Eq.trans ?_ (exchange l x a (nb l x) (fun y v => hit (gate s y v))
    (fun v => paths l v (mat x) k))
  apply congr_total
  intro y m
  have st : stable (fun v => hit (gate s y v)*paths l v (mat x) k) := by
    intro u v h
    dsimp only
    rw [respect s y _ v h]
    exact congrArg (hit (gate s y v)*·) (stable_tail l nd full odd x k hk _ _ h)
  have q := through l nd full y x 0 _ (stable_steps l nd full a _ st)
  refine q.trans ?_
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  have d : edge (stepV x t) x=true := by
    rw [swapped]
    simp [edge,sign,Farey.turn]
  simp [Mixing.walks,d,hit]
theorem exact_choice (x z : Frame R) :
    choices l true x z=hit (edge x z) ∧
    choices l false x z=(l.length:Int)*hit (z==x)+2*(1-hit (line x z)) := by
  constructor
  · unfold choices
    simp only [gate,↓reduceIte,symm z]
    exact Farey.single l nd full x z
  · rw [symm z]
    exact (laws l nd full odd).common x z
theorem overlap (x : Frame R) (i k : Nat) (hi : i<2+1+k) (hk : 1≤k) :
    number l (2+1+k) (fun w => Y x i w && Y x (i+1) w)=count l (1+k) := by
  refine (formula l nd full odd true x i 1 k hi hk).trans ?_
  rw [anchored l (1+k) x,←closing l x x 1 k,Segment.one,Segment.one]
  apply congr_total
  intro y m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  simp [(exact_choice l nd full odd _ _).1,hit,edge,sign,Farey.turn]
end Insertion
end
section
-- Collision
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Collision
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
omit odd in
theorem first (x : Frame R) : count l 1=0 := by
  rw [anchored l 1 x,last_step l nd full _ _ (ok x)]
  have h : ¬same x.x (bot (mat x)) := by
    have h := x.det
    simp only [mat,bot,same,Cuts.flip,cross,Prod.ext_iff] at *
    grind
  simp [hit,h]
theorem second (x : Frame R) : count l 2=1 := by
  have h := Distance.at_edge l nd full odd x (stepV x 0) 0 (Or.inl (Farey.turn x 0))
  rw [←h]
  simp [Mixing.walks,hit,edge,sign,Farey.turn]
theorem loops (x : Frame R) (a : Nat) :
    Mixing.walks (nb l) edge x a x=(l.length:Int)*count l (a+1) := by
  cases a with
  | zero =>
    rw [Nat.zero_add,first l nd full x]
    have h : ¬sign (cross x.x x.x) := by simp only [sign,cross];grind
    simp [Mixing.walks,edge,h,hit]
  | succ a =>
    change total (nb l x) (Mixing.walks (nb l) edge x a)=(l.length:Int)*count l (a+2)
    rw [mapped,Int.mul_comm,←Distance.const l]
    apply congr_total
    intro t _
    apply Distance.at_edge l nd full odd
    have h := Farey.turn x t
    simp only [sign,cross] at *
    grind
theorem diagonal (x : Frame R) (a b : Nat) (ha : 1≤a) (hb : 1≤b) :
    stepSum l x a (fun z => hit (z==x)*paths l z (mat x) b)=
    (l.length:Int)*count l a*count l b := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  rw [through l nd full x x k _ (stable_tail l nd full odd x b hb),
    loops l nd full odd,←anchored]
theorem coincidence (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 1≤a) (hb : 1≤b) :
    number l (a+b) (Gluing.check x true a i)=
    (l.length:Int)*count l a*count l b := by
  rw [Sample.measure,←diagonal l nd full odd x a b ha hb]
  have q := ArcCounts.rotate l i (a+b) (Nat.le_of_lt hi) (fun w => hit (run x (w.take a)==x))
  refine Eq.trans ?_ (q.trans (Splice.split l x a b (fun z => hit (z==x))))
  apply congr_total
  intro w m
  have e := size l _ w m
  simp only [Gluing.check,gate,↓reduceIte,(interpretation x w i a (by omega) (by omega)).2]
end Collision
end
section
-- Rare
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Rare
theorem powers {p : Int} (hp : 1≤p) {a b : Nat} (h : a≤b) : p^a≤p^b := by
  induction b with
  | zero => rw [show a=0 by omega];omega
  | succ b ih =>
    by_cases k : a=b+1
    · rw [k];omega
    have q := Int.mul_le_mul_of_nonneg_left hp (show 0≤p^b from Int.pow_nonneg (by omega))
    rw [Int.mul_one,←Int.pow_succ] at q
    exact Int.le_trans (ih (by omega)) q
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem sizes (x : Frame R) (a : Nat) (ha : 2≤a) :
    0<count l a ∧ count l a≤4*(l.length:Int)^(a-3) := by
  by_cases e : a=2
  · subst a
    rw [Collision.second l nd full odd x]
    rw [show 2-3=0 by decide,Int.pow_zero];omega
  have e := Sizes.estimate l nd full odd hp x a (by omega)
  exact ⟨e.2.1,e.2.2.2.1⟩
theorem cost (x : Frame R) (a b : Nat) (ha : 1≤a) (hb : 1≤b) (h : 5≤a+b) :
    (l.length:Int)*((l.length:Int)*count l a*count l b) ≤ 32*count l (a+b) := by
  have e := Sizes.estimate l nd full odd hp x (a+b) (by omega)
  have pos := e.2.1
  by_cases ea : a=1
  · subst a; rw [Collision.first l nd full x,Int.mul_zero,Int.zero_mul,Int.mul_zero];omega
  by_cases eb : b=1
  · subst b; rw [Collision.first l nd full x,Int.mul_zero,Int.mul_zero];omega
  let p : Int := l.length
  have r := sizes l nd full odd hp x a (by omega)
  have s := sizes l nd full odd hp x b (by omega)
  have t := Int.mul_le_mul r.2 s.2 (Int.le_of_lt s.1) (Int.le_trans (Int.le_of_lt r.1) r.2)
  have d : count l a*count l b≤16*p^((a-3)+(b-3)) := by
    rw [Int.pow_add];unfold p;grind
  have f := Int.mul_le_mul_of_nonneg_left d (show 0≤p^2 from Int.pow_nonneg (by unfold p;omega))
  rw [Int.mul_left_comm (p^2) 16,←Int.pow_add] at f
  have cmp := powers (p:=p) (by unfold p;omega) (show 2+((a-3)+(b-3))≤a+b-3 by omega)
  have k := e.2.2.1
  unfold p at cmp f
  grind
theorem agreement (x : Frame R) (i a b : Nat) (hi : i<a+b) (ha : 1≤a) (hb : 1≤b) (h : 5≤a+b) :
    (l.length:Int)*number l (a+b) (Gluing.check x true a i)≤32*count l (a+b) := by
  rw [Collision.coincidence l nd full odd x i a b hi ha hb]
  exact cost l nd full odd hp x a b ha hb h
end Rare
end
section
-- Incident
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Insertion
namespace Incident
theorem compare {A : Type} (L : List A) (f g : A → Int) (h : ∀ x, f x≤g x) :
    total L f≤total L g := by
  induction L with
  | nil => simp [total]
  | cons x L ih => exact Int.add_le_add (h x) ih
variable {R : Type} [Field R] (l : List R)
theorem path_pos (x y : Frame R) (k : Nat) : 0≤paths l y (mat x) k := by
  open scoped Classical in
    have e (w : List R) : 0≤hit (decide (agrees (mul (M w) (mat y)) (mat x))) := by
      unfold hit; split <;> decide
    have h := compare (alphabet l k) _ _ e
    rw [Distance.const,Int.zero_mul] at h
    exact h
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem choices_bound (s : Bool) (x v : Frame R) :
    choices l s x v≤(l.length:Int)*hit (v==x)+2 := by
  have e := exact_choice l nd full odd x v
  cases s with
  | false => rw [e.2];unfold hit;split <;> split <;> grind
  | true => rw [e.1];unfold hit;split <;> split <;> grind
theorem unscaled (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤
    (l.length:Int)*((l.length:Int)*count l a*count l k)+2*count l (a+k) := by
  rw [formula l nd full odd s x i a k hi hk,←Collision.diagonal l nd full odd x a k ha hk,
    anchored l (a+k) x,←closing l x x a k,stepSum,stepSum,stepSum,←scale,←scale,←Distance.add]
  apply compare
  intro w
  have t := Int.mul_le_mul_of_nonneg_right (choices_bound l nd full odd s x (run x w)) (path_pos l x (run x w) k)
  rw [Int.add_mul,Int.mul_assoc] at t
  exact t
variable (hp : 3≤(l.length:Int))
include hp
theorem loss (x : Frame R) (m : Nat) (h : 5≤m) :
    (l.length:Int)^2*count l m≤8*count l (2+m) := by
  have e := (Single.return_rate l nd full odd hp x 0 (2+m) (by omega) (by omega))
  dsimp only at e
  have t := (e.2 (by omega)).1
  rw [e.1,show 2+m-2=m by omega] at t
  grind
theorem conditional (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) (h : 5≤a+k) :
    number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤ 34*count l (a+k) := by
  have u := unscaled l nd full odd s x i a k hi ha hk
  have v := Rare.cost l nd full odd hp x a k ha hk h
  omega
theorem bound (s : Bool) (x : Frame R) (i a k : Nat)
    (hi : i<2+a+k) (ha : 1≤a) (hk : 1≤k) (h : 5≤a+k) :
    (l.length:Int)^2*number l (2+a+k) (Crossing.events x true s 1 1 a i) ≤
      272*count l (2+a+k) := by
  have u := conditional l nd full odd hp s x i a k hi ha hk h
  have v := loss l nd full odd hp x (a+k) h
  have t := Int.mul_le_mul_of_nonneg_left u (show 0≤(l.length:Int)^2 from Int.pow_nonneg (by omega))
  rw [Int.mul_left_comm _ 34] at t
  rw [←Nat.add_assoc 2 a k] at v
  omega
end Incident
end
section
-- Orbit
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
namespace Orbit
variable {R : Type} [Field R]
def vertex (x : Frame R) (w : List R) (i : Nat) := visit x w (i%w.length)
noncomputable def link (x : Frame R) (r : Bool) (u v : Nat) (w : List R) :=
  gate r (vertex x w u) (vertex x w v)
noncomputable def ret (x : Frame R) (i : Nat) := link x true i (i+2)
noncomputable def event (x : Frame R) (s : Bool) (u v : Nat) (w : List R) :=
  if s then link x true u v w else
    link x false u v w &&
    !(decide (v=u+3) && (ret x u w || ret x (u+1) w)) &&
    !(decide (u+w.length=v+3) && (ret x v w || ret x (v+1) w))
theorem forget (x : Frame R) (s : Bool) (u v : Nat) (w : List R)
    (h : event x s u v w=true) : link x s u v w=true := by
  cases s <;> simp [event] at h ⊢
  · exact h.1.1
  · exact h
theorem exchange (x : Frame R) (s : Bool) (u v : Nat) (w : List R) :
    link x s u v w=link x s v u w := by
  cases s
  · exact swapped _ _
  · exact Transport.symm _ _
theorem turn_eq (x : Frame R) (w : List R) (i : Nat) :
    vertex x w (i+w.length)=vertex x w i := by
  simp [vertex,Nat.add_mod_right]
theorem entire (x : Frame R) (w : List R) (sw : solution w) (i : Nat) (hi : i<2*w.length) :
    same (visit x w i).x (vertex x w i).x := by
  unfold vertex
  by_cases h : i<w.length
  · rw [Nat.mod_eq_of_lt h];exact Or.inl rfl
  obtain ⟨t,rfl⟩ : ∃ t, i=w.length+t := ⟨i-w.length,by omega⟩
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  exact period x w sw t (by omega)
theorem gate_change (x y u v : Frame R) (r : Bool) (a : same x.x y.x) (b : same u.x v.x) :
    gate r x u=gate r y v := by
  have e (x u : Frame R) : gate r x u=gate r u x := by
    cases r
    · exact swapped _ _
    · exact Transport.symm _ _
  rw [respect r x _ _ b,e x v,e y v,respect r v _ _ a]
theorem read (x : Frame R) (r : Bool) (u d : Nat) (w : List R) (sw : solution w)
    (h : u+d<2*w.length) :
    Gluing.check x r d u w=link x r u (u+d) w :=
  gate_change _ _ _ _ r (entire x w sw u (by omega)) (entire x w sw _ h)
theorem read_pair (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) (sw : solution w)
    (h : i+(a+j)+b<2*w.length) :
    Gluing.pair x r s a j b i w =
      (link x r i (i+a) w && link x s (i+(a+j)) (i+(a+j)+b) w) := by
  rw [Gluing.pair,read x _ _ _ _ sw (by omega),read x _ _ _ _ sw h]
theorem read_cross (x : Frame R) (r s : Bool) (a j b i : Nat) (w : List R) (sw : solution w)
    (h : i+a+(j+b)<2*w.length) :
    Crossing.events x r s a j b i w =
      (link x r i (i+(a+j)) w && link x s (i+a) (i+a+(j+b)) w) := by
  rw [Crossing.events,read x _ _ _ _ sw (by omega),read x _ _ _ _ sw h]
theorem bound_by (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (n : Nat) (f g : List R → Bool)
    (h : ∀ w, w.length=n → solution w → f w=true → g w=true) :
    number l n f ≤ number l n g := by
  apply Int.ofNat_le.mpr
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist (sample l nd full n).1)
  intro w m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  obtain ⟨len,sw⟩ := ((sample l nd full n).2.2 w).mp a
  exact List.mem_filter.mpr ⟨a,h w len sw b⟩
end Orbit
end
section
-- Offsets
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit
open scoped Classical
namespace Offsets
variable {R : Type} [Field R]
def proper (s : Bool) (n u v : Nat) :=
  2≤v-u ∧ v+2≤u+n ∧ v<n ∧
  (s=true → (v=u+2 ∨ u+n=v+2) ∧ ¬(u=0 ∧ v=2))
noncomputable def both (x : Frame R) (i u v : Nat) (s : Bool) (w : List R) :=
  ret x i w && event x s (i+u) (i+v) w
theorem exclusions (x : Frame R) (w : List R) (i u v : Nat)
    (h : both x i u v false w=true) :
    ¬(u=0 ∧ v=2) ∧ ¬(u=0 ∧ v=3) ∧ ¬(u=2 ∧ v+1=w.length) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have e := forget _ _ _ _ _ b
  refine ⟨?_,?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    have d : same (vertex x w (i+2)).x (vertex x w i).x := _root_.of_decide_eq_true a
    have c : sign (cross (vertex x w i).x (vertex x w (i+2)).x) := _root_.of_decide_eq_true e
    simp only [same,sign,cross,Prod.ext_iff,Cuts.flip] at d c
    grind
  · rintro ⟨rfl,rfl⟩
    simp [event,a] at b
  · rintro ⟨rfl,hv⟩
    have c : ret x (i+v+1) w=ret x i w := by
      unfold ret link
      rw [show i+v+1+2=i+2+w.length by omega,show i+v+1=i+w.length by omega,turn_eq,turn_eq]
    have e' : i+2+w.length=i+v+3 := by omega
    simp [event,c,e',a] at b
theorem options (x : Frame R) (w : List R) (s : Bool) (i u v n : Nat) (hn : 7≤n)
    (valid : proper s n u v) (len : w.length=n) (h : both x i u v s w=true) :
    (u=0 → 4≤v) ∧ (2≤u → 3≤width true+(u-2+(width s+(n-v)))) := by
  unfold proper at valid
  cases s with
  | false =>
    have a := exclusions x w i u v h
    simp only [width,↓reduceIte,Bool.false_eq_true]
    omega
  | true =>
    have z := valid.2.2.2 rfl
    simp only [width,↓reduceIte]
    omega
theorem period_link (x : Frame R) (s : Bool) (w : List R) (i a n : Nat) (len : w.length=n) :
    link x s (i%n) (i%n+a) w=link x s i (i+a) w := by
  subst n
  unfold link vertex
  rw [Nat.mod_mod,Nat.mod_add_mod]
theorem none (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (n : Nat) (f : List R → Bool) (h : ∀ w, w.length=n → f w=true → False) :
    number l n f=0 := by
  have e : (population l n).filter f=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact h w (((sample l nd full n).2.2 w).mp a).1 b
  simp [number,e]
end Offsets
end
section
-- ReturnPairs
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Offsets
namespace ReturnPairs
variable {R : Type} [Field R]
theorem left (x : Frame R) (s : Bool) (w : List R) (i v n : Nat) (len : w.length=n)
    (sw : solution w) (hn : 7≤n) (hv : 4≤v) (lt : v<n)
    (h : both x i 0 v s w=true) :
    Gluing.pair x s true (n-v) 0 2 ((i+v)%n) w=true := by
  have q := Nat.mod_lt (i+v) (show 0<n by omega)
  rw [read_pair x s true _ _ _ _ w sw (by omega),Nat.add_zero,Nat.add_assoc _ _ 2]
  have a := period_link x s w (i+v) (n-v) n len
  have b := period_link x true w (i+v+(n-v)) 2 n len
  have d := period_link x true w ((i+v)%n+(n-v)) 2 n len
  rw [←Nat.add_assoc ((i+v)%n) (n-v) 2,a,←d,Nat.mod_add_mod,b,show i+v+(n-v)=i+n by omega]
  rw [show i+n+2=i+2+n by omega]
  obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp h
  rw [Orbit.exchange x s]
  have f := forget _ _ _ _ _ e
  simp only [Nat.add_zero] at f
  unfold link
  rw [←len,turn_eq,turn_eq]
  exact Bool.and_eq_true_iff.mpr ⟨f,u⟩
theorem middle (x : Frame R) (s : Bool) (w : List R) (i v n : Nat) (len : w.length=n)
    (sw : solution w) (hi : i<n) (hv : 3≤v) (lt : v<n)
    (h : both x i 1 v s w=true) :
    Crossing.events x true s 1 1 (v-2) i w=true := by
  rw [read_cross x _ _ _ _ _ _ w sw (by omega),show i+1+(1+(v-2))=i+v by omega]
  obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨u,forget _ _ _ _ _ e⟩
theorem right (x : Frame R) (s : Bool) (w : List R) (i u v n : Nat) (len : w.length=n)
    (sw : solution w) (hi : i<n) (hu : 2≤u) (hv : u<v) (lt : v<n)
    (h : both x i u v s w=true) :
    Gluing.pair x true s 2 (u-2) (v-u) i w=true := by
  rw [read_pair x _ _ _ _ _ _ w sw (by omega),show 2+(u-2)=u by omega,
      show i+u+(v-u)=i+v by omega]
  obtain ⟨a,e⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a,forget _ _ _ _ _ e⟩
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (s : Bool) (i u v n : Nat)
    (hn : 7≤n) (hi : i<n) (valid : proper s n u v) :
    (l.length:Int)^2*number l n (both x i u v s)≤272*count l n := by
  have pos := (Sizes.estimate l nd full odd hp x n (by omega)).2.1
  have red (g : List R → Bool) (h : ∀ w, w.length=n → solution w → both x i u v s w=true → g w=true)
      (e : (l.length:Int)^2*number l n g≤272*count l n) :
      (l.length:Int)^2*number l n (both x i u v s)≤272*count l n :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full n _ _ h) (Int.pow_nonneg (by omega))) e
  by_cases op : (u=0 → 4≤v) ∧ (2≤u → 3≤width true+(u-2+(width s+(n-v))))
  · obtain ⟨d1,d2,d3,d4⟩ := valid
    by_cases a : u=0
    · subst u
      have hv := op.1 rfl
      have q := Nat.mod_lt (i+v) (show 0<n by omega)
      have z := Separated.bound l nd full odd hp x s true ((i+v)%n) (n-v) 0 2 (v-2)
        (by omega) (by omega) (by decide) (by omega) (by intro t;have := d4 t;omega)
        (by simp) (by
          cases s with
          | false => simp [width];omega
          | true => have := d4 rfl; simp [width];omega)
      rw [show n-v+0+2+(v-2)=n by omega] at z
      exact red _ (fun w len sw h => left x s w i v n len sw hn hv d3 h) (by omega)
    by_cases b : u=1
    · subst u
      have z := Incident.bound l nd full odd hp s x i (v-2) (n-v) (by omega)
        (by omega) (by omega) (by omega)
      rw [show 2+(v-2)+(n-v)=n by omega] at z
      exact red _ (fun w len sw h => middle x s w i v n len sw hi (by omega) d3 h) z
    have z := Separated.bound l nd full odd hp x true s i 2 (u-2) (v-u) (n-v)
      (by omega) (by decide) d1 (by omega) (by simp) (by intro t;have := d4 t;omega)
      (op.2 (by omega))
    rw [show 2+(u-2)+(v-u)+(n-v)=n by omega] at z
    exact red _ (fun w len sw h => right x s w i u v n len sw hi (by omega) (by omega) d3 h) (by omega)
  · have e := Offsets.none l nd full n (both x i u v s)
      (fun w len h => op (Offsets.options x w s i u v n hn valid len h))
    rw [e,Int.mul_zero];omega
end ReturnPairs
end
section
-- Noncrossing
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Offsets
namespace Noncrossing
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
noncomputable def residuals (x : Frame R) (i a j b : Nat) (w : List R) :=
  event x false i (i+a) w && event x false (i+(a+j)) (i+(a+j)+b) w
include nd full odd hp
theorem original (x : Frame R) (i a j b k : Nat) (hi : i<a+j+b+k)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    let n := a+j+b+k
    (a+1)+(b+1)+(j+k+2)=n+4 ∧
    number l n (fun w => E x i a w && E x (i+(a+j)) b w) =
      count l (a+1)*(count l (b+1)*count l (j+k+2)) ∧
    (l.length:Int)^2*number l n (residuals x i a j b)≤128*count l n := by
  refine ⟨by omega,PairCounts.three_faces l nd full odd x i a j b k hi ha hb hk,?_⟩
  have h := Separated.bound l nd full odd hp x false false i a j b k hi ha hb hk
    (by simp) (by simp) (by simp [width];omega)
  apply Int.le_trans _ h
  apply Int.mul_le_mul_of_nonneg_left _ (Int.pow_nonneg (by omega))
  apply bound_by l nd full
  intro w len sw e
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
  rw [read_pair x _ _ _ _ _ _ w sw (by omega)]
  exact Bool.and_eq_true_iff.mpr ⟨forget _ _ _ _ _ u,forget _ _ _ _ _ v⟩
theorem conditional (x : Frame R) (s : Bool) (i u v n : Nat)
    (hn : 7≤n) (hi : i<n) (valid : proper s n u v) :
    0<number l n (Y x i) ∧
    (l.length:Int)*number l n (both x i u v s) ≤ 2176*number l n (Y x i) := by
  have h := ReturnPairs.original l nd full odd hp x s i u v n hn hi valid
  have a := Sizes.estimate l nd full odd hp x n (by omega)
  have b := Sizes.estimate l nd full odd hp x (n-2) (by omega)
  have m := a.2.2.2.1
  rw [show n-3=2+(n-2-3) by omega,Int.pow_add] at m
  have k : 0<(l.length:Int)^2 := Int.pow_pos (by omega)
  have z := Int.mul_le_mul_of_nonneg_left b.2.2.1 (Int.le_of_lt k)
  rw [returns l nd full odd x i n hi (by omega)]
  refine ⟨Int.mul_pos (by omega) b.2.1,?_⟩
  have d : number l n (both x i u v s) ≤ 2176*count l (n-2) :=
    Int.le_of_mul_le_mul_left (by grind) k
  rw [Int.mul_left_comm 2176]
  exact Int.mul_le_mul_of_nonneg_left d (by omega)
end Noncrossing
end
section
-- Correction
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit
open scoped Classical
namespace Correction
variable {R : Type} [Field R]
theorem force (x : Frame R) (w : List R) (sw : solution w) (hn : 7≤w.length)
    (i : Nat) (hi : i<w.length) (h : ret x i w=true ∨ ret x (i+1) w=true) :
    E x i 3 w=true := by
  have e (j : Nat) (hj : j+2<2*w.length) : Y x j w=ret x j w :=
    read x true j 2 w sw hj
  rw [←e i (by omega),←e (i+1) (by omega)] at h
  rcases h with h|h
  · have q : same (visit x w (i+2)).x (visit x w i).x := _root_.of_decide_eq_true h
    have a := (signed_edge _ _ (visit x w (i+3)).x q).mp (Around.adjacent x w (i+2) (by omega))
    simp [E,edge,a]
  · exact (Around.forces x w i hi (by omega) h).1
theorem difference (x : Frame R) (w : List R) (sw : solution w) (hn : 7≤w.length)
    (i : Nat) (hi : i<w.length) :
    hit (event x false i (i+3) w) =
      hit (E x i 3 w)-hit (Y x i w)-hit (Y x (i+1) w)+hit (Y x i w && Y x (i+1) w) := by
  have c : E x i 3 w=link x false i (i+3) w := read x false i 3 w sw (by omega)
  have d (j : Nat) (h : j+2<2*w.length) : Y x j w=ret x j w := read x true j 2 w sw h
  have f := force x w sw hn i hi
  rw [d i (by omega),d (i+1) (by omega)]
  simp only [event,show i+w.length≠i+3+3 by omega,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,←c]
  cases a : ret x i w <;> cases b : ret x (i+1) w <;> cases e : E x i 3 w <;>
    simp [a,b,e,hit] at * <;> grind
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem exact (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n) :
    number l n (event x false i (i+3)) =
      number l n (E x i 3)-2*((l.length:Int)*count l (n-2))+count l (n-2) := by
  have a := returns l nd full odd x i n hi (by omega)
  have b : number l n (Y x (i+1))=(l.length:Int)*count l (n-2) := by
    by_cases u : i+1<n
    · exact returns l nd full odd x _ _ u (by omega)
    rw [←returns l nd full odd x 0 n (by omega) (by omega),number,number]
    congr 2
    apply List.filter_congr
    intro w m
    obtain ⟨len,sw⟩ := ((sample l nd full n).2.2 w).mp m
    change Gluing.check x true 2 (i+1) w=Gluing.check x true 2 0 w
    rw [read _ _ _ _ _ sw (by omega),read _ _ 0 _ _ sw (by omega),←Offsets.period_link x true w (i+1) 2 n len,
      show (i+1)%n=0 by rw [show i+1=n by omega,Nat.mod_self]]
  have t := Insertion.overlap l nd full odd x i (n-3) (by omega) (by omega)
  rw [show 2+1+(n-3)=n by omega,show 1+(n-3)=n-2 by omega] at t
  have sum (f : List R → Bool) : number l n f=total (population l n) (fun w => hit (f w)) :=
    Labelled.mass _ _
  have e : number l n (event x false i (i+3)) +
      (number l n (Y x i)+number l n (Y x (i+1))) =
      number l n (E x i 3)+number l n (fun w => Y x i w && Y x (i+1) w) := by
    simp only [sum,←Distance.add]
    apply congr_total
    intro w m
    obtain ⟨len,sw⟩ := ((sample l nd full n).2.2 w).mp m
    rw [difference x w sw (by omega) i (by omega)]
    omega
  omega
theorem original (hp : 3≤(l.length:Int)) (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n) :
    let p : Int := l.length
    let t := count l n
    let u := number l n (event x false i (i+3))
    Sizes.near (p*(p*u-t)) (176*t) := by
  have a := Single.chord_rate l nd full odd hp x i 3 (n-3) (by omega) (by decide) (by omega)
  dsimp only at a
  rw [show 3+(n-3)=n by omega] at a
  have d := a.2.2 hn
  have b := Single.return_rate l nd full odd hp x i n hi (by omega)
  dsimp only at b
  have h := (b.2 hn).2
  rw [b.1] at h
  have m := Incident.loss l nd full odd hp x (n-2) (by omega)
  rw [show 2+(n-2)=n by omega] at m
  have q := Int.mul_nonneg (show 0≤(l.length:Int)^2 from Int.pow_nonneg (by omega))
    (Int.le_of_lt (Sizes.estimate l nd full odd hp x (n-2) (by omega)).2.1)
  rw [show Errors.coeff 3 (n-3)=3 by simp [Errors.coeff]] at d
  dsimp only
  rw [exact l nd full odd x n i hn hi]
  unfold Sizes.near at *
  constructor <;> grind
end Correction
end
section
-- Vertices
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample
open scoped Classical
namespace Vertices
variable {R : Type} [Field R]
noncomputable def reps (V : List (Frame R)) :=
  ∀ x, total V (fun z => hit (z==x))=1
noncomputable def reduce : List (Frame R) → List (Frame R)
  | [] => []
  | x::L => if L.any (fun z => z==x) then reduce L else x::reduce L
theorem eq_test (x y z : Frame R) (e : (x==y)=true) : (z==x)=(z==y) := by
  have h : same x.x y.x := _root_.of_decide_eq_true e
  have t : same z.x x.x ↔ same z.x y.x := by
    simp only [same,Prod.ext_iff,Cuts.flip] at *
    grind
  change decide (same z.x x.x)=decide (same z.x y.x)
  simp [t]
theorem mass (L : List (Frame R)) (y : Frame R) :
    total (reduce L) (fun z => hit (z==y))=hit (L.any (fun z => z==y)) := by
  induction L with
  | nil => simp [reduce,total,hit]
  | cons x L ih =>
    rw [reduce,List.any_cons]
    by_cases h : (x==y)=true
    · have t : L.any (fun z => z==x)=L.any (fun z => z==y) := by
        simp only [eq_test x y _ h]
      rw [t,h]
      cases a : L.any (fun z => z==y) <;> simp [total,hit,a,h] at ih ⊢ <;> omega
    · have e := Bool.eq_false_iff.mpr h
      rw [e]
      split <;> simp [total,hit,e] at ih ⊢ <;> exact ih
noncomputable def lift (x : Frame R) (z : R × R) :=
  if h : z=(0,0) then x else Classical.choose (frame_exists z h)
theorem exists_reps (l : List R) (full : ∀ t, t ∈ l) (x : Frame R) :
    ∃ V : List (Frame R), reps V := by
  let L := (Strata.cart l l).map (lift x)
  refine ⟨reduce L,?_⟩
  intro y
  have nz : y.x≠(0,0) := by
    intro e
    have d := y.det
    simp only [cross,e] at d
    grind
  have a : (lift x y.x).x=y.x := by
    rw [lift,dite_eq_right nz]
    exact Classical.choose_spec (frame_exists _ nz)
  have m : lift x y.x ∈ L :=
    List.mem_map.mpr ⟨y.x,(Strata.cart_mem l l _ _).mpr ⟨full _,full _⟩,rfl⟩
  have e : (lift x y.x==y)=true := _root_.decide_eq_true (show same (lift x y.x).x y.x from Or.inl a)
  rw [mass,List.any_eq_true.mpr ⟨_,m,e⟩]
  rfl
variable (V : List (Frame R)) (hV : reps V)
include hV
theorem point (x : Frame R) (f : Frame R → Int) (hf : stable f) :
    total V (fun z => hit (x==z)*f z)=f x := by
  calc
    _ = total V (fun z => f x*hit (z==x)) := by
      apply congr_total
      intro z _
      rw [Transport.symm x z]
      by_cases h : same z.x x.x
      · rw [hf _ _ h,Int.mul_comm]
      · have e : (z==x)=false := decide_eq_false h
        simp [hit,e]
    _ = _ := by rw [scale,hV,Int.mul_one]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem expand (x : Frame R) (a : Nat) (f : Frame R → Int) (hf : stable f) :
    stepSum l x (a+1) f=total V (fun z => Mixing.walks (nb l) edge z a x*f z) := by
  have e (z : Frame R) := (through l nd full x z a f hf).symm
  simp only [e,stepSum]
  rw [Sieve.swap V]
  apply congr_total
  intro w _
  simp only [Transport.symm (run x w),Int.mul_comm _ (f (run x w))]
  rw [scale,hV (run x w),Int.mul_one]
theorem neighbours (x : Frame R) (f : Frame R → Int) (hf : stable f) :
    total V (fun z => hit (edge x z)*f z)=total (nb l x) f := by
  rw [←Segment.one]
  exact (expand V hV l nd full x 0 f hf).symm
end Vertices
end
section
-- Regular
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices
open scoped Classical
namespace Regular
variable {R : Type} [Field R]
noncomputable def A (x y : Frame R) := hit (edge x y)
noncomputable def D (x y : Frame R) := hit (line x y)
theorem sym (x y : Frame R) : A x y=A y x := by
  rw [A,A,swapped]
theorem edge_ok (x : Frame R) : stable (A x) := by
  intro y z h
  exact congrArg hit (respect false x y z h)
theorem line_ok (x : Frame R) : stable (fun y => D y x) := by
  intro y z h
  have e : cross y.x x.x=0 ↔ cross z.x x.x=0 := by
    simp only [same,Cuts.flip,cross,Prod.ext_iff] at *
    grind
  simp only [D,line,hit,decide_eq_true_eq,e]
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem degree (x : Frame R) : total V (A x)=l.length := by
  have e := neighbours V hV l nd full x (fun _ => 1) (by intro _ _ _;rfl)
  simp only [Int.mul_one,Distance.const,Int.one_mul,nb,List.length_map] at e
  exact e
theorem reverse (x : Frame R) : total V (fun y => A y x)=l.length := by
  simp only [sym _ x]
  exact degree V hV l nd full x
theorem average (f : Frame R → Int) (hf : stable f) :
    total V (fun x => total (nb l x) f)=(l.length:Int)*total V f := by
  simp only [←neighbours V hV l nd full _ f hf]
  rw [swap,←scale]
  apply congr_total
  intro z _
  simp only [Int.mul_comm _ (f z),scale]
  rw [show total V (fun x => hit (edge x z))=(l.length:Int) from reverse V hV l nd full z,Int.mul_comm]
theorem card (x : Frame R) (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) :
    2*(V.length:Int)=(l.length:Int)^2-1 := by
  have g := laws l nd full odd
  have a := average V hV l nd full (fun z => D z x) (line_ok x)
  have b := average V hV l nd full (fun z => A z x) (by
    intro y z h
    dsimp only
    rw [sym y x,sym z x]
    exact edge_ok x y z h)
  rw [reverse V hV l nd full] at b
  have d (y : Frame R) : total (nb l y) (fun z => D z x)=1+(-1)*D y x := by
    rw [show total (nb l y) (fun z => D z x)=1-D y x from g.lines y x];grind
  have c (y : Frame R) : total (nb l y) (fun z => A z x)=
      (l.length:Int)*hit (y==x)+(2+(-2)*D y x) := by
    rw [show total (nb l y) (fun z => A z x)=
        (l.length:Int)*hit (y==x)+2*(1-D y x) from g.common y x]
    grind
  simp only [d,Distance.add,scale,Distance.const] at a
  simp only [c,Distance.add,scale,Distance.const,hV x] at b
  have key : (l.length:Int)*(2*total V (fun z => D z x))=(l.length:Int)*((l.length:Int)-1) := by grind
  have h := Int.eq_of_mul_eq_mul_left (by omega) key
  grind
end Regular
end
section
-- Common
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular
open scoped Classical
namespace Common
variable {R : Type} [Field R]
noncomputable def B (l : List R) (x y : Frame R) := Mixing.walks (nb l) edge y 1 x
noncomputable def leg (a : Bool) (x y : Frame R) : Int := if a then A x y else 1
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem two (x y : Frame R) :
    total V (fun z => A x z*A y z)=B l x y := by
  have e := neighbours V hV l nd full x _ (edge_ok y)
  refine e.trans ?_
  change _ = total (nb l x) (fun z => A z y)
  exact congr_total _ _ _ (fun z _ => sym y z)
theorem all (z : Frame R) : total V (fun y => B l y z)=(l.length:Int)^2 := by
  have e (y : Frame R) := (two V hV l nd full y z).symm
  simp only [e]
  rw [swap]
  simp only [show ∀ (a b : Frame R), A a b*A z b=A z b*A a b from
    fun a b => Int.mul_comm _ _,scale]
  have k (b : Frame R) : total V (fun a => A a b)=(l.length:Int) := Regular.reverse V hV l nd full b
  simp only [k]
  simp only [Int.mul_comm _ (l.length:Int),scale,degree V hV l nd full]
  grind
omit hV nd full in
theorem fixed (x : Frame R) (f g : Frame R → Int) (L : List (Frame R))
    (h : ∀ z, edge x z=true → f z=g z) :
    total L (fun z => A x z*f z)=total L (fun z => A x z*g z) := by
  apply congr_total
  intro z _
  cases t : edge x z
  · simp [A,t,hit]
  · rw [h z t]
variable (odd : (2:R)≠0)
include odd
omit hV in
theorem on_edge (x y : Frame R) (e : edge x y=true) : B l x y=2 := by
  have a := Distance.adjacent x y (_root_.of_decide_eq_true e)
  rw [B,(laws l nd full odd).common,a.1,a.2.2]
  simp [hit]
theorem three (x z : Frame R) (e : edge x z=true) :
    total V (fun y => A x y*B l y z)=3*(l.length:Int)-2 := by
  have h : stable (fun y => B l y z) := by
    intro u v f
    exact Distance.same_start l nd full odd u v z 1 f
  refine (neighbours V hV l nd full x _ h).trans ?_
  change Mixing.walks (nb l) edge z 2 x=_
  have a := Distance.adjacent x z (_root_.of_decide_eq_true e)
  rw [Mixing.three (laws l nd full odd),a.2.1,a.2.2]
  simp [hit];omega
theorem row (a b c : Bool) (x z : Frame R) (e : edge x z=true) :
    let p : Int := l.length
    total V (fun y => leg a x y*(leg b y z*
      total V (fun w => A y w*leg c z w))) =
    if c then
      if b then (if a then 4 else 2*p) else (if a then 3*p-2 else p^2)
    else
      if b then (if a then 2*p else p^2) else (if a then p^2 else (V.length:Int)*p) := by
  have d := degree V hV l nd full
  have t := two V hV l nd full
  have u : total V (fun y => A x y*A z y)=2 :=
    (t x z).trans (on_edge l nd full odd _ _ e)
  have k (y : Frame R) : A y z*B l y z=2*A y z := by
    cases k : edge y z
    · simp [A,hit,k]
    · rw [on_edge l nd full odd _ _ k,Int.mul_comm]
  have g := Regular.reverse V hV l nd full z
  dsimp only
  cases c <;> cases a <;> cases b <;>
    simp only [leg,Bool.false_eq_true,↓reduceIte,Int.one_mul,Int.mul_one,t,k,d]
  · rw [Distance.const];grind
  · simp only [Int.mul_comm _ (l.length:Int),scale,g];grind
  · simp only [Int.mul_comm _ (l.length:Int),scale,d];grind
  · simp only [←Int.mul_assoc,sym _ z]
    simp only [Int.mul_comm _ (l.length:Int),scale,u]
  · exact all V hV l nd full z
  · rw [scale,g]
  · exact three V hV l nd full odd x z e
  · simp only [Int.mul_left_comm _ 2,sym _ z,scale,u]
    decide
end Common
end
section
-- Quadruples
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common
namespace Quadruples
variable {R : Type} [Field R]
abbrev Q (R : Type) [Field R] := Frame R → Frame R → Frame R → Frame R → Int
def sum (V : List (Frame R)) (f : Q R) :=
  total V (fun x => total V (fun y => total V (fun z => total V (f x y z))))
theorem roll (V : List (Frame R)) (f : Q R) :
    sum V f=sum V (fun y z w x => f x y z w) := by
  unfold sum
  rw [swap]
  apply congr_total
  intro y _
  rw [swap]
  apply congr_total
  intro z _
  rw [swap]
noncomputable def weight (a b c d : Bool) (x y z w : Frame R) :=
  A x z*(leg a x y*(leg b y z*(A y w*(leg c z w*leg d w x))))
noncomputable def maps (V : List (Frame R)) (a b c d : Bool) := sum V (weight a b c d)
theorem turn (V : List (Frame R)) (a b c d : Bool) :
    maps V a b c d=maps V b c d a := by
  rw [maps,roll,maps]
  congr 1
  funext y z w x
  unfold weight
  rw [sym x z]
  ac_rfl
def units (a b c d : Bool) := a.toNat+b.toNat+c.toNat+d.toNat
def value (p v : Int) (a b c d : Bool) :=
  match units a b c d with
  | 0 => (p*v)^2
  | 1 => v*p^3
  | 2 => if ((a && c) || (b && d)) then p*v*(3*p-2) else 2*p^2*v
  | _ => 4*p*v
theorem turn_value (p v : Int) (a b c d : Bool) :
    value p v a b c d=value p v b c d a := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0)
include hV nd full odd
theorem normal (a b c : Bool) :
    maps V a b c false=value l.length V.length a b c false := by
  let p : Int := l.length
  let v : Int := V.length
  let cost : Int :=
    if c then
      if b then (if a then 4 else 2*p) else (if a then 3*p-2 else p^2)
    else
      if b then (if a then 2*p else p^2) else (if a then p^2 else v*p)
  have t (x : Frame R) :
      total V (fun y => total V (fun z => total V (weight a b c false x y z)))=cost*p := by
    rw [swap]
    unfold weight
    simp only [show ∀ w : Frame R, leg false w x=1 from fun _ => rfl,Int.mul_one,scale]
    refine Eq.trans (fixed x _ (fun _ => cost) V ?_) ?_
    · intro z e
      exact row V hV l nd full odd a b c x z e
    · simp only [Int.mul_comm _ cost,scale,degree V hV l nd full];rfl
  unfold maps sum
  simp only [t,Distance.const]
  change cost*p*v=value p v a b c false
  unfold cost
  cases a <;> cases b <;> cases c <;>
    simp [value,units,Bool.toNat] <;> grind
theorem original (a b c d : Bool) (ok : units a b c d≤3) :
    maps V a b c d=value l.length V.length a b c d := by
  cases d with
  | false => exact normal V hV l nd full odd _ _ _
  | true =>
    rw [turn,turn_value]
    cases a with
    | false => exact normal V hV l nd full odd _ _ _
    | true =>
      rw [turn,turn_value]
      cases b with
      | false => exact normal V hV l nd full odd _ _ _
      | true =>
        rw [turn,turn_value]
        cases c with
        | false => exact normal V hV l nd full odd _ _ _
        | true => contradiction
end Quadruples
end
section
-- Kernel
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common
open scoped Classical
namespace Kernel
variable {R : Type} [Field R] (l : List R)
noncomputable def pathsOf (n : Nat) (x y : Frame R) := Mixing.walks (nb l) edge y (n-1) x
def base (x : Frame R) (t : R) : Frame R :=
  ⟨x.x,(stepV x t).x,Farey.turn _ _⟩
theorem sym_line (x y : Frame R) : line x y=line y x := by
  have e : cross x.x y.x=0 ↔ cross y.x x.x=0 := by simp only [cross];grind
  simp only [line,e]
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include nd full odd
theorem sym (n : Nat) (x y : Frame R) : pathsOf l n x y=pathsOf l n y x :=
  Distance.invariant l nd full odd _ _ _ _ _ (Transport.symm _ _) (swapped _ _) (sym_line _ _)
theorem stable (n : Nat) (x : Frame R) :
    Segment.stable (fun y => pathsOf l n x y) := by
  intro y z h
  dsimp only
  rw [sym l nd full odd n x y,sym l nd full odd n x z]
  exact Distance.same_start l nd full odd y z x _ h
theorem close (x w : Frame R) (d : Nat) (hd : 1≤d) :
    total l (fun t => paths l w (mat (base x t)) d)=pathsOf l d w x := by
  rw [sym l nd full odd]
  by_cases h : d=1
  · subst d
    change _ = hit (edge x w)
    rw [←Farey.single l nd full,mapped]
    apply congr_total
    intro t _
    rw [last_step l nd full _ _ (ok _)]
    have e : same w.x (bot (mat (base x t))) ↔ same (stepV x t).x w.x := by
      simp only [same,bot,mat,base,Cuts.flip,Prod.ext_iff];grind
    change _ = hit (decide (same (stepV x t).x w.x))
    simp only [hit,decide_eq_true_eq,e]
  obtain ⟨a,rfl⟩ : ∃ a, d=a+2 := ⟨d-2,by omega⟩
  change _=total (nb l x) (Mixing.walks (nb l) edge w a)
  rw [mapped]
  apply congr_total
  intro t _
  rw [words_walks l nd full w (Distance.prev (base x t)) _ (ok _) rfl]
  have e : same (Distance.prev (base x t)).x (stepV x t).x := Or.inr rfl
  have q := stable l nd full odd (a+1) w _ _ e
  exact q.trans (sym l nd full odd (a+1) w (stepV x t))
omit odd in
theorem split (V : List (Frame R)) (hV : reps V) (x : Frame R) (n : Nat) (hn : 1≤n)
    (f : Frame R → Int) (hf : Segment.stable f) :
    stepSum l x n f=total V (fun z => pathsOf l n x z*f z) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  exact Vertices.expand V hV l nd full x k f hf
end Kernel
end
section
-- Cylinder
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Cylinder
variable {R : Type} [Field R]
def invariant (f : Q R) :=
  ∀ x y z w x' y' z' w' : Frame R, same x.x x'.x → same y.x y'.x →
    same z.x z'.x → same w.x w'.x → f x y z w=f x' y' z' w'
def read (x : Frame R) (a b c : Nat) (f : Q R) (w : List R) :=
  f x (run x (w.take a)) (run x (w.take (a+b))) (run x (w.take (a+b+c)))
variable (l : List R)
theorem raw (x : Frame R) (a b c d : Nat) (f : Q R) :
    weigh l (a+b+c+d) (read x a b c f) =
      stepSum l x a (fun y => stepSum l y b (fun z =>
        stepSum l z c (fun w => f x y z w*paths l w (mat x) d))) := by
  rw [weigh,show a+b+c+d=a+(b+(c+d)) by omega,split_sum]
  unfold stepSum
  apply congr_total
  intro u mu
  have hu := size l _ u mu
  rw [split_sum]
  apply congr_total
  intro v mv
  have hv := size l _ v mv
  rw [split_sum]
  apply congr_total
  intro z mz
  have hz := size l _ z mz
  dsimp only
  unfold paths
  rw [←scale]
  apply congr_total
  intro w _
  have e : read x a b c f (u++(v++(z++w))) =
      f x (run x u) (run (run x u) v) (run (run (run x u) v) z) := by
    subst a b c
    simp only [read,List.take_add,←List.drop_drop,List.drop_left,List.take_left,Around.append]
  rw [e,←Around.append,←Around.append,matrix,←assoc,←concat]
  simp only [List.append_assoc,twist_iff _ _ (ok x) (run_ok _ (ok x) _),path_twist _ _ _ (ok x),
    solution,hit,decide_eq_true_eq]
  split <;> split <;> grind
def congruous (g : Frame R → Frame R → Int) :=
  ∀ y z y' z' : Frame R, same y.x y'.x → same z.x z'.x → g y z=g y' z'
variable (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem stable_sum (a : Nat) (f : Frame R → Frame R → Int) (hf : congruous f) :
    stable (fun x => stepSum l x a (f x)) := by
  intro x y h
  have e : f x=f y := funext (fun z => hf _ _ _ _ h (Or.inl rfl))
  dsimp only
  rw [e]
  exact stable_steps l nd full a (f y) (fun u v r => hf y u y v (Or.inl rfl) r) x y h
variable (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
include odd hV
theorem free (x : Frame R) (a b c d : Nat) (f : Q R) (hf : invariant f)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    weigh l (a+b+c+d) (read x a b c f) =
    total V (fun y => Kernel.pathsOf l a x y *
      total V (fun z => Kernel.pathsOf l b y z *
        total V (fun w => Kernel.pathsOf l c z w * (f x y z w * paths l w (mat x) d)))) := by
  let g := fun y z w => f x y z w * paths l w (mat x) d
  have r (y z w y' z' w' : Frame R) (i : same y.x y'.x) (j : same z.x z'.x) (k : same w.x w'.x) :
      g y z w=g y' z' w' := by
    unfold g
    rw [hf x y z w x y' z' w' (Or.inl rfl) i j k,show paths l w (mat x) d = _ from stable_tail l nd full odd x d hd w w' k]
  have t (y : Frame R) : stable (fun z => stepSum l z c (g y z)) :=
    stable_sum l nd full c _ (fun z w z' w' j k => r _ _ _ _ _ _ (Or.inl rfl) j k)
  have u : stable (fun y => stepSum l y b (fun z => stepSum l z c (g y z))) := by
    apply stable_sum l nd full
    intro y z y' z' i j
    have e : g y z=g y' z := funext (fun w => r _ _ _ _ _ _ i (Or.inl rfl) (Or.inl rfl))
    dsimp only
    rw [e]
    exact t y' z z' j
  rw [raw,Kernel.split l nd full V hV x a ha _ u]
  apply congr_total
  intro y _
  rw [Kernel.split l nd full V hV _ _ hb _ (t y)]
  congr 1
  apply congr_total
  intro z _
  rw [Kernel.split l nd full V hV _ _ hc _ (show stable (g y z) from
    fun w w' k => r _ _ _ _ _ _ (Or.inl rfl) (Or.inl rfl) k)]
end Cylinder
end
section
-- FourTrace
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace FourTrace
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
noncomputable def product (a b c d : Nat) (f : Q R) (x y z w : Frame R) :=
  Kernel.pathsOf l a x y * (Kernel.pathsOf l b y z *
    (Kernel.pathsOf l c z w * (f x y z w * Kernel.pathsOf l d w x)))
include nd full odd hV
theorem original (a b c d : Nat) (f : Q R) (hf : Cylinder.invariant f)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (M : Int) (hm : ∀ x : Frame R, weigh l (a+b+c+d) (Cylinder.read x a b c f)=M) :
    (V.length:Int)*((l.length:Int)*M)=sum V (product l a b c d f) := by
  rw [Int.mul_comm,←Distance.const]
  unfold sum product
  apply congr_total
  intro x _
  have e (t : R) :
      M=total V (fun y => Kernel.pathsOf l a x y *
        total V (fun z => Kernel.pathsOf l b y z *
          total V (fun w => Kernel.pathsOf l c z w * (f x y z w * paths l w (mat (Kernel.base x t)) d)))) := by
    rw [←hm (Kernel.base x t),Cylinder.free l nd full odd V hV _ _ _ _ _ _ hf ha hb hc hd]
    have j (y : Frame R) : Kernel.pathsOf l a (Kernel.base x t) y=Kernel.pathsOf l a x y :=
      Distance.same_start l nd full odd _ _ _ _ (Or.inl rfl)
    have k : f (Kernel.base x t)=f x := by
      funext y z w
      exact hf _ _ _ _ _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    simp only [j,k]
  rw [Int.mul_comm,←Distance.const,congr_total _ _ _ (fun t _ => e t),swap]
  apply congr_total
  intro y _
  rw [scale,swap,←scale]
  apply congr_total
  intro z _
  rw [scale,swap,←scale,←scale]
  apply congr_total
  intro w _
  rw [scale,scale,Kernel.close l nd full odd x w d hd]
end FourTrace
end
section
-- Good
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Good
variable {R : Type} [Field R]
noncomputable def skip (k : Nat) (x y : Frame R) := !(decide (k=2) && gate true x y)
noncomputable def test (a b c d : Nat) (x y z w : Frame R) :=
  gate false x z && gate false y w && skip a x y && skip b y z && skip c z w && skip d x w
noncomputable def f (a b c d : Nat) (x y z w : Frame R) := hit (test a b c d x y z w)
noncomputable def good (x : Frame R) (i a b c d : Nat) (u : List R) :=
  test a b c d (Orbit.vertex x u i) (Orbit.vertex x u (i+a))
    (Orbit.vertex x u (i+(a+b))) (Orbit.vertex x u (i+(a+b+c)))
theorem invariant (a b c d : Nat) : Cylinder.invariant (f (R:=R) a b c d) := by
  intro x y z w x' y' z' w' i j k h
  unfold f test skip
  rw [Orbit.gate_change _ _ _ _ false i k,Orbit.gate_change _ _ _ _ false j h,
      Orbit.gate_change _ _ _ _ true i j,Orbit.gate_change _ _ _ _ true j k,
      Orbit.gate_change _ _ _ _ true k h,Orbit.gate_change _ _ _ _ true i h]
theorem independent (a b c d : Nat) (x y : Frame R) (u : List R) :
    Cylinder.read x a b c (f a b c d) u=Cylinder.read y a b c (f a b c d) u := by
  unfold Cylinder.read f test skip
  rw [PairCounts.along false x y,show a+b+c=a+(b+c) by omega,
      PairCounts.endpoints false x y u a (b+c),PairCounts.along true x y,
      PairCounts.endpoints true x y u a b,←Nat.add_assoc,
      PairCounts.endpoints true x y u (a+b) c,PairCounts.along true x y]
theorem raw (l : List R) (x : Frame R) (i a b c d : Nat) (hi : i<a+b+c+d) (y : Frame R) :
    weigh l (a+b+c+d) (Cylinder.read y a b c (f a b c d)) =
      number l (a+b+c+d) (good x i a b c d) := by
  rw [←ArcCounts.rotate l i _ (by omega),Sample.measure,weigh,weigh]
  apply congr_total
  intro u m
  have len := size l _ _ m
  by_cases sw : solution u
  · have h := invariant a b c d (visit x u i) (visit x u (i+a))
      (visit x u (i+(a+b))) (visit x u (i+(a+b+c))) _ _ _ _
      (Orbit.entire x u sw _ (by omega)) (Orbit.entire x u sw _ (by omega))
      (Orbit.entire x u sw _ (by omega)) (Orbit.entire x u sw _ (by omega))
    rw [advance x u i a (by omega) (by omega),advance x u i (a+b) (by omega) (by omega),
        advance x u i (a+b+c) (by omega) (by omega)] at h
    rw [independent _ _ _ _ y (visit x u i)]
    exact congrArg (· * hit (decide (solution u))) h
  · simp [hit,sw]
end Good
end
section
-- GapFactors
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace GapFactors
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
def cost (p : Int) (a : Nat) := 3*p^(a-2)
noncomputable def kept (a : Nat) (x y : Frame R) := hit (Good.skip a x y)*Kernel.pathsOf l a x y
noncomputable def limit (a : Nat) (x y : Frame R) := cost l.length a*leg (decide (a=1)) x y
theorem hit_and (u v : Bool) : hit (u && v)=hit u*hit v := by cases u <;> cases v <;> decide
theorem pos (x y : Frame R) : 0≤A x y := by unfold A hit;split <;> decide
def within (a b : Int) := 0≤a ∧ a≤b
theorem mult {a b c d : Int} (h : within a b) (t : within c d) : within (a*c) (b*d) :=
  ⟨Int.mul_nonneg h.1 t.1,Int.mul_le_mul h.2 t.2 t.1 (Int.le_trans h.1 h.2)⟩
include nd full odd
theorem two (x y : Frame R) : within (kept l 2 x y) 2 := by
  change within (hit (Good.skip 2 x y)*Mixing.walks (nb l) edge y 1 x) _
  rw [(Farey.laws l nd full odd).common]
  simp only [Good.skip,gate,↓reduceIte,Transport.symm y x,decide_true,Bool.true_and]
  cases x==y <;> cases line x y <;> simp [within,hit]
include hp
theorem bound (a : Nat) (ha : 1≤a) (x y : Frame R) : within (kept l a x y) (limit l a x y) := by
  by_cases h : a=1
  · subst a
    change within (1*A x y) (3*A x y)
    have := pos x y
    unfold within;omega
  by_cases j : a=2
  · subst a
    have u := two l nd full odd x y
    change within _ 3
    exact ⟨u.1,by have := u.2;omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, a=k+3 := ⟨a-3,by omega⟩
  have q : Good.skip (k+3) x y=true := by simp [Good.skip]
  simp only [kept,limit,q,show hit true=1 by rfl,Int.one_mul,decide_eq_false h,leg,
    Bool.false_eq_true,↓reduceIte,Int.mul_one]
  exact WalkSample.upper l nd full odd hp k x y
theorem term (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (x y z w : Frame R) :
    FourTrace.product l a b c d (Good.f a b c d) x y z w ≤
      (cost l.length a*cost l.length b*cost l.length c*cost l.length d)*
      weight (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1)) x y z w := by
  have q : Good.skip d x w=Good.skip d w x := by simp [Good.skip,gate,Transport.symm x w]
  have t := (mult (mult (show within (A x z) (A x z) from ⟨pos x z,Int.le_refl _⟩)
    (show within (A y w) (A y w) from ⟨pos y w,Int.le_refl _⟩))
    (mult (mult (bound l nd full odd hp _ ha x y) (bound l nd full odd hp _ hb y z))
    (mult (bound l nd full odd hp _ hc z w) (bound l nd full odd hp _ hd w x)))).2
  simp only [FourTrace.product,Good.f,Good.test,hit_and,q,
     show ∀ r s : Frame R, hit (gate false r s)=A r s from fun _ _ => rfl,weight]
  unfold kept limit at t
  exact Int.le_trans (Int.le_of_eq (by ac_rfl : _ = _)) (Int.le_trans t (Int.le_of_eq (by ac_rfl)))
end GapFactors
end
section
-- Exponents
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Exponents
open GapFactors
theorem cases_bound (p v : Int) (hp : 3≤p) (hv : 0≤v) (h : v≤p^2)
    (a b c d : Bool) (hs : units a b c d≤3) :
    value p v a b c d ≤ 4*p^(6-units a b c d) := by
  have pp : 0≤p^2 := Int.pow_nonneg (by omega)
  have q : within (p*v) (p*p^2) :=
    mult ⟨by omega,Int.le_refl _⟩ ⟨hv,h⟩
  have r := (mult q q).2
  have s := Int.mul_le_mul_of_nonneg_right h (show 0≤p^3 from Int.pow_nonneg (by omega))
  have t := (mult q (show within (3*p-2) (3*p) from ⟨by omega,by omega⟩)).2
  have u := Int.mul_le_mul_of_nonneg_left h (show 0≤2*p^2 by omega)
  have w := q.2
  have p6 : 0≤p^6 := Int.pow_nonneg (by omega)
  have p5 : 0≤p^5 := Int.pow_nonneg (by omega)
  have p4 : 0≤p^4 := Int.pow_nonneg (by omega)
  unfold value
  generalize units a b c d=k at *
  match k with
  | 0 => change (p*v)^2≤4*p^6;grind
  | 1 => change v*p^3≤4*p^5;grind
  | 2 => change (if _ then _ else _)≤4*p^4;split <;> grind
  | 3 => change 4*p*v≤4*p^3;grind
  | _+4 => omega
def s (a b c d : Nat) := units (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1))
theorem indices (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (hn : 7≤a+b+c+d) :
    s a b c d≤3 ∧ (a-2)+(b-2)+(c-2)+(d-2)+(6-s a b c d)=a+b+c+d-2 := by
  by_cases i : a=1 <;> by_cases j : b=1 <;> by_cases k : c=1 <;> by_cases r : d=1 <;>
    simp [s,units,i,j,k,r] <;> omega
theorem calc_bound (p v : Int) (hp : 3≤p) (hv : 0≤v) (h : v≤p^2)
    (a b c d : Nat) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (hn : 7≤a+b+c+d) :
    (cost p a*cost p b*cost p c*cost p d)*
      value p v (decide (a=1)) (decide (b=1)) (decide (c=1)) (decide (d=1)) ≤ 324*p^(a+b+c+d-2) := by
  have ⟨k,e⟩ := indices a b c d ha hb hc hd hn
  have t (j : Nat) : 0≤cost p j := Int.mul_nonneg (by decide) (Int.pow_nonneg (by omega))
  have q := Int.mul_le_mul_of_nonneg_left (cases_bound p v hp hv h _ _ _ _ k)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (t a) (t b)) (t c)) (t d))
  refine Int.le_trans q (Int.le_of_eq ?_)
  rw [←e,Int.pow_add,Int.pow_add,Int.pow_add,Int.pow_add]
  unfold cost s
  rw [show (324:Int)=3*3*3*3*4 by decide]
  ac_rfl
theorem ratio (p v M T : Int) (hp : 3≤p) (hv : 2*v=p^2-1) (hm : 0≤M)
    (n : Nat) (hn : 7≤n) (r : p^(n-3)≤2*T) (t : v*(p*M)≤324*p^(n-2)) :
    p^2*M≤1944*T := by
  have pp : 3≤p^2 := by have := Int.mul_le_mul hp hp (by decide) (by omega);grind
  have q := Int.mul_le_mul_of_nonneg_right (show p^2≤3*v by omega) hm
  rw [show n-2=(n-3)+1 by omega,Int.pow_succ] at t
  have e : v*M≤324*p^(n-3) := Int.le_of_mul_le_mul_left
    (show p*(v*M)≤p*(324*p^(n-3)) by grind) (by omega)
  grind
end Exponents
end
section
-- Interior
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Interior
open Good GapFactors Exponents
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (i a b c d : Nat)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) (hn : 7≤a+b+c+d) (hi : i<a+b+c+d) :
    (l.length:Int)^2*number l (a+b+c+d) (good x i a b c d) ≤ 1944*count l (a+b+c+d) := by
  obtain ⟨V,hV⟩ := Vertices.exists_reps l full x
  have e := Regular.card V hV l nd full x odd hp
  have h := Sizes.estimate l nd full odd hp x _ (show 3≤a+b+c+d by omega)
  refine ratio _ _ _ _ hp e (Int.natCast_nonneg _) _ hn h.2.2.1 ?_
  rw [FourTrace.original l nd full odd V hV a b c d (f a b c d) (invariant _ _ _ _)
    ha hb hc hd _ (raw l x i a b c d hi)]
  have t := calc_bound l.length V.length hp (Int.natCast_nonneg _) (by omega) a b c d ha hb hc hd hn
  rw [←Quadruples.original V hV l nd full odd _ _ _ _ (indices a b c d ha hb hc hd hn).1] at t
  refine Int.le_trans ?_ t
  unfold maps sum
  rw [←scale]
  apply Incident.compare
  intro u
  rw [←scale]
  apply Incident.compare
  intro y
  rw [←scale]
  apply Incident.compare
  intro z
  rw [←scale]
  exact Incident.compare _ _ _ (term l nd full odd hp _ _ _ _ ha hb hc hd u y z)
end Interior
end
section
-- Pivot
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit
namespace Pivot
variable {R : Type} [Field R]
theorem reduce_ret (x : Frame R) (w : List R) (i a : Nat) :
    ret x (i%w.length+a) w=ret x (i+a) w := by
  unfold ret link vertex
  rw [Nat.add_assoc,Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_assoc]
theorem reduce_event (x : Frame R) (w : List R) (i a : Nat) (s : Bool) :
    event x s (i%w.length) (i%w.length+a) w=event x s i (i+a) w := by
  have e := reduce_ret x w i 0
  rw [Nat.add_zero,Nat.add_zero] at e
  unfold event
  rw [Offsets.period_link _ _ _ _ _ _ rfl,Offsets.period_link _ _ _ _ _ _ rfl,
      e,reduce_ret,reduce_ret,Nat.add_assoc,Nat.add_assoc,reduce_ret]
  simp only [Nat.add_left_cancel_iff,Nat.add_assoc]
theorem reverse_ret (x : Frame R) (w : List R) (i : Nat) :
    ret x (i+w.length) w=ret x i w := by
  unfold ret link
  rw [show i+w.length+2=i+2+w.length by omega,turn_eq,turn_eq]
theorem reverse_event (x : Frame R) (w : List R) (i j : Nat) (s : Bool) :
    event x s j (i+w.length) w=event x s i j w := by
  have e (r : Bool) : link x r j (i+w.length) w=link x r i j w := by
    rw [exchange]
    unfold link
    rw [turn_eq]
  unfold event
  rw [e,e,reverse_ret,show i+w.length+1=i+1+w.length by omega,reverse_ret]
  simp only [show j+w.length=i+w.length+3 ↔ j=i+3 by omega]
  grind
noncomputable def bad (x : Frame R) (i a : Nat) (w : List R) :=
  ret x i w && event x false i (i+a) w
theorem bound (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (x : Frame R) (n i a : Nat)
    (hn : 7≤n) (ha : 2≤a) (hu : a+2≤n) :
    (l.length:Int)^2*number l n (bad x i a) ≤272*count l n := by
  have t := ReturnPairs.original l nd full odd hp x false (i%n) 0 a n hn (Nat.mod_lt _ (by omega))
    (by simp [Offsets.proper];omega)
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full n _ _ ?_)
    (Int.pow_nonneg (by omega))) t
  intro w len _ h
  subst n
  have e := reduce_ret x w i 0
  simp only [Nat.add_zero] at e
  rw [Offsets.both,Nat.add_zero,e,reduce_event]
  exact h
end Pivot
end
section
-- Discard
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace Discard
variable {R : Type} [Field R]
noncomputable def pair (x : Frame R) (i a b c : Nat) (w : List R) :=
  event x false i (i+(a+b)) w && event x false (i+a) (i+(a+b+c)) w
theorem local_skip (x : Frame R) (w : List R) (i k : Nat) (h : ret x i w≠true) :
    Good.skip k (vertex x w i) (vertex x w (i+k))=true := by
  by_cases e : k=2
  · subst k
    unfold ret link at h
    simp [Good.skip,h]
  · simp [Good.skip,e]
theorem cover (x : Frame R) (w : List R) (i a b c d : Nat) (len : w.length=a+b+c+d)
    (t : pair x i a b c w=true) :
    Good.good x i a b c d w=true ∨ bad x i (a+b) w=true ∨ bad x (i+a) (b+c) w=true ∨
    bad x (i+(a+b)) (c+d) w=true ∨ bad x (i+(a+b+c)) (d+a) w=true := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
  by_cases r : ret x i w=true
  · exact Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨r,u⟩))
  by_cases s : ret x (i+a) w=true
  · right;right;left
    rw [bad,show i+a+(b+c)=i+(a+b+c) by omega]
    exact Bool.and_eq_true_iff.mpr ⟨s,v⟩
  by_cases m : ret x (i+(a+b)) w=true
  · right;right;right;left
    rw [bad,show i+(a+b)+(c+d)=i+w.length by omega,reverse_event]
    exact Bool.and_eq_true_iff.mpr ⟨m,u⟩
  by_cases n : ret x (i+(a+b+c)) w=true
  · right;right;right;right
    rw [bad,show i+(a+b+c)+(d+a)=i+a+w.length by omega,reverse_event]
    exact Bool.and_eq_true_iff.mpr ⟨n,v⟩
  left
  have j := local_skip x w _ b s
  have k := local_skip x w _ c m
  have l := local_skip x w _ d n
  rw [show i+a+b=i+(a+b) by omega] at j
  rw [show i+(a+b)+c=i+(a+b+c) by omega] at k
  rw [show i+(a+b+c)+d=i+w.length by omega,turn_eq] at l
  have rev (y z : Frame R) : Good.skip d y z=Good.skip d z y := by simp [Good.skip,gate,Transport.symm y z]
  rw [rev] at l
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨forget _ _ _ _ _ u,forget _ _ _ _ _ v⟩,
      local_skip x w _ a r⟩,j⟩,k⟩,l⟩
theorem union5 (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (n : Nat)
    (f g a b c d : List R → Bool) (h : ∀ w, w.length=n → f w=true →
      g w=true ∨ a w=true ∨ b w=true ∨ c w=true ∨ d w=true) :
    number l n f≤number l n g+number l n a+number l n b+number l n c+number l n d := by
  have q (L : List (List R)) (ok : ∀ w ∈ L, w.length=n) :
      total L (fun w => hit (f w))≤
        total L (fun w => hit (g w)+hit (a w)+hit (b w)+hit (c w)+hit (d w)) := by
    induction L with
    | nil => exact Int.le_refl _
    | cons w L ih =>
      apply Int.add_le_add _ (ih (fun v hv => ok v (List.mem_cons_of_mem _ hv)))
      have e := h w (ok w (by simp))
      unfold hit
      grind
  simp only [number,Labelled.mass,←Distance.add]
  exact q _ (fun w m => (((sample l nd full n).2.2 w).mp m).1)
end Discard
end
section
-- Alternating
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
namespace Alternating
open Orbit Pivot
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem original (x : Frame R) (i a b c d : Nat)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) (hn : 7≤a+b+c+d) (hi : i<a+b+c+d) :
    (l.length:Int)^2*number l (a+b+c+d) (Discard.pair x i a b c)≤3032*count l (a+b+c+d) := by
  have e := Discard.union5 l nd full (a+b+c+d) (Discard.pair x i a b c)
    (Good.good x i a b c d) (bad x i (a+b)) (bad x (i+a) (b+c)) (bad x (i+(a+b)) (c+d))
    (bad x (i+(a+b+c)) (d+a)) (fun w len => Discard.cover x w i a b c d len)
  have z := Int.mul_le_mul_of_nonneg_left e (show 0≤(l.length:Int)^2 from Int.pow_nonneg (by omega))
  simp only [Int.mul_add] at z
  have g := Interior.original l nd full odd hp x i a b c d ha hb hc hd hn hi
  have s := bound l nd full odd hp x _ i (a+b) hn (by omega) (by omega)
  have t := bound l nd full odd hp x _ (i+a) (b+c) hn (by omega) (by omega)
  have u := bound l nd full odd hp x _ (i+(a+b)) (c+d) hn (by omega) (by omega)
  have v := bound l nd full odd hp x _ (i+(a+b+c)) (d+a) hn (by omega) (by omega)
  omega
end Alternating
end
section
-- Entries
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace Entries
variable {R : Type} [Field R]
def valid (n : Nat) (r : Bool) (i a : Nat) :=
  i<n ∧ 2≤a ∧ a+2≤n ∧ (if r then a=2 else i+a<n)
noncomputable def joint (x : Frame R) (r s : Bool) (i a j b : Nat) (w : List R) :=
  event x r i (i+a) w && event x s j (j+b) w
theorem shift_event (x : Frame R) (w : List R) (r : Bool) (i j : Nat) :
    event x r (i+w.length) (j+w.length) w=event x r i j w := by
  rw [reverse_event,reverse_event]
theorem offset (n : Nat) (r s : Bool) (i a j b : Nat)
    (hn : 7≤n) (p : valid n r i a) (q : valid n s j b)
    (ne : ¬(r=s ∧ i=j ∧ a=b)) :
    ∃ u v, 2≤v-u ∧ v+2≤u+n ∧ v<n ∧ (s=true → v=u+2 ∨ u+n=v+2) ∧
      ¬(r=s ∧ u=0 ∧ v=a) ∧
      ∀ (x : Frame R) (w : List R), w.length=n → event x s (i+u) (i+v) w=event x s j (j+b) w := by
  obtain ⟨ip,ha,ka,ea⟩ := p
  obtain ⟨jp,hb,kb,eb⟩ := q
  let t := if i≤j then j-i else j+n-i
  have ht : i+t=j ∨ i+t=j+n := by unfold t;split <;> omega
  have lt : t<n := by unfold t;split <;> omega
  have e (x : Frame R) (w : List R) (len : w.length=n) :
      event x s (i+t) (i+(t+b)) w=event x s j (j+b) w := by
    rcases ht with h|h
    · rw [←Nat.add_assoc,h]
    · rw [show i+(t+b)=j+b+w.length by omega,show i+t=j+w.length by omega,shift_event]
  by_cases h : t+b<n
  · refine ⟨t,t+b,by omega,by omega,h,?_,?_,e⟩
    · intro k;subst s;simp at eb;omega
    · rintro ⟨rfl,h0,h1⟩;exact ne ⟨rfl,by omega,by omega⟩
  · refine ⟨t+b-n,t,by omega,by omega,lt,?_,?_,?_⟩
    · intro k;subst s;simp at eb;omega
    · rintro ⟨rfl,h0,h1⟩
      cases r <;> simp at ea eb <;> omega
    · intro x w len
      rw [←e x w len,show i+(t+b)=i+(t+b-n)+w.length by omega,reverse_event]
end Entries
end
section
-- OrderedPairs
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Pivot
namespace OrderedPairs
variable {R : Type} [Field R]
theorem second (x : Frame R) (w : List R) (i a b : Nat) :
    event x false (i%w.length+a) (i%w.length+a+b) w=event x false (i+a) (i+a+b) w := by
  rw [←reduce_event x w (i%w.length+a),Nat.mod_add_mod,reduce_event]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem placed (x : Frame R) (n i a j b k : Nat) (len : a+j+b+k=n)
    (ha : 2≤a) (hb : 2≤b) (hk : 1≤k) :
    (l.length:Int)^2*number l n (Noncrossing.residuals x i a j b)≤3032*count l n := by
  subst n
  have t := (Noncrossing.original l nd full odd hp x (i%(a+j+b+k)) a j b k
    (Nat.mod_lt _ (by omega)) ha hb hk).2.2
  have h : 0≤count l (a+j+b+k) := Int.le_of_lt (Sizes.estimate l nd full odd hp x _ (by omega)).2.1
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full _ _
    (Noncrossing.residuals x (i%(a+j+b+k)) a j b) ?_) (Int.pow_nonneg (by omega))) (by omega)
  intro w len _ e
  rw [←len,Noncrossing.residuals,reduce_event,second]
  exact e
noncomputable def inter (x : Frame R) (i a u v : Nat) (w : List R) :=
  event x false i (i+a) w && event x false (i+u) (i+v) w
theorem original (x : Frame R) (n i a u v : Nat) (hn : 7≤n) (hi : i<n)
    (ha : 2≤a) (ka : a+2≤n) (hu : 2≤v-u) (kv : v+2≤u+n) (hv : v<n) (ne : ¬(u=0 ∧ v=a)) :
    (l.length:Int)^2*number l n (inter x i a u v)≤3032*count l n := by
  have sub (f : List R → Bool) (t : (l.length:Int)^2*number l n f≤3032*count l n)
      (h : ∀ w, w.length=n → inter x i a u v w=f w) :
      (l.length:Int)^2*number l n (inter x i a u v)≤3032*count l n :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full n _ _
      (fun w len _ e => (h w len).symm.trans e)) (Int.pow_nonneg (by omega))) t
  by_cases h : a≤u
  · apply sub _ (placed l nd full odd hp x n i a (u-a) (v-u) (n-v) (by omega) ha hu (by omega))
    intro w _
    rw [inter,Noncrossing.residuals,show a+(u-a)=u by omega,show i+u+(v-u)=i+v by omega]
  by_cases z : u=0
  · subst u
    by_cases e : a<v
    · apply sub _ (placed l nd full odd hp x n (i+v) (n-v) 0 a (v-a) (by omega) (by omega) ha (by omega))
      intro w len
      rw [inter,Noncrossing.residuals,Nat.add_zero,Nat.add_zero,show i+v+(n-v)=i+w.length by omega,
          reverse_event,show i+w.length+a=i+a+w.length by omega,Entries.shift_event,Bool.and_comm]
    · apply sub _ (placed l nd full odd hp x n (i+a) (n-a) 0 v (a-v) (by omega) (by omega) (by omega) (by omega))
      intro w len
      rw [inter,Noncrossing.residuals,Nat.add_zero,Nat.add_zero,show i+a+(n-a)=i+w.length by omega,
          reverse_event,show i+w.length+v=i+v+w.length by omega,Entries.shift_event]
  by_cases e : v≤a
  · apply sub _ (placed l nd full odd hp x n (i+u) (v-u) (a-v) (n-a) u (by omega) hu (by omega) (by omega))
    intro w len
    rw [inter,Noncrossing.residuals,show i+u+(v-u)=i+v by omega,show i+u+(v-u+(a-v))=i+a by omega,
        show i+a+(n-a)=i+w.length by omega,reverse_event,Bool.and_comm]
  have t := Alternating.original l nd full odd hp x i u (a-u) (v-a) (n-v)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show u+(a-u)+(v-a)+(n-v)=n by omega] at t
  apply sub _ t
  intro w _
  rw [inter,Discard.pair,show u+(a-u)=a by omega,show a+(v-a)=v by omega]
end OrderedPairs
end
section
-- TwoEntries
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Vertices Regular Common Quadruples
open scoped Classical
open Orbit Entries
namespace TwoEntries
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem ordered (x : Frame R) (n : Nat) (hn : 7≤n) (r s : Bool) (i a j b : Nat)
    (p : valid n r i a) (q : valid n s j b) (ne : ¬(r=s ∧ i=j ∧ a=b)) (rs : s=true → r=true) :
    (l.length:Int)^2*number l n (joint x r s i a j b)≤3032*count l n := by
  obtain ⟨u,v,hu,kv,hv,se,e,t⟩ := offset (R:=R) n r s i a j b hn p q ne
  have h (f : List R → Bool) (z : (l.length:Int)^2*number l n f≤3032*count l n)
      (g : ∀ w, w.length=n → joint x r s i a j b w=f w) :
      (l.length:Int)^2*number l n (joint x r s i a j b)≤3032*count l n :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (Orbit.bound_by l nd full n _ _
      (fun w len _ y => (g w len).symm.trans y)) (Int.pow_nonneg (by omega))) z
  obtain ⟨hi,ha,ka,pa⟩ := p
  cases r with
  | true =>
    simp at pa
    subst a
    have z := ReturnPairs.original l nd full odd hp x s i u v n hn hi
      ⟨hu,kv,hv,fun hs => ⟨se hs,fun bad => e ⟨hs.symm,bad⟩⟩⟩
    have pos := (Sizes.estimate l nd full odd hp x n (by omega)).2.1
    apply h (Offsets.both x i u v s) (by omega)
    intro w len
    rw [joint,Offsets.both,t x w len]
    rfl
  | false =>
    have f : s=false := by grind
    subst s
    apply h _ (OrderedPairs.original l nd full odd hp x n i a u v hn hi ha ka hu kv hv
      (fun b => e ⟨rfl,b⟩))
    intro w len
    rw [joint,OrderedPairs.inter,t x w len]
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (r s : Bool) (i a j b : Nat)
    (p : valid n r i a) (q : valid n s j b) (ne : ¬(r=s ∧ i=j ∧ a=b)) :
    (l.length:Int)^2*number l n (joint x r s i a j b)≤3032*count l n := by
  by_cases e : s=true → r=true
  · exact ordered l nd full odd hp x n hn r s i a j b p q ne e
  have t : joint x r s i a j b=joint x s r j b i a := by funext w;exact Bool.and_comm _ _
  rw [t]
  exact ordered l nd full odd hp x n hn s r j b i a q p (by grind) (by grind)
end TwoEntries
end
section
-- Span
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
namespace Span
abbrev D := Nat × Nat
abbrev Slot := Bool × Nat × Nat
def proper (n : Nat) (e : D) := Frieze.diagonal n e.1 e.2
def family (n : Nat) (S : List D) := S.Nodup ∧ ∀ e ∈ S, proper n e
def d (n i : Nat) : D := if i+3<n then (i,i+3) else (i+3-n,i)
def three (n : Nat) (e : D) := decide (e.2=e.1+3 ∨ e.1+n=e.2+3)
def start (e : D) := if e.2=e.1+3 then e.1 else e.2
def prev (n i : Nat) := if i=0 then n-1 else i-1
def next (n i : Nat) := if i+1<n then i+1 else 0
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (d n i)
def listed (n : Nat) (S : List D) (i : Nat) := pick n S i || pick n S (prev n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
def L (n : Nat) (S : List D) := 2*S.length+r n S
def returns (n : Nat) (S : List D) := (List.range n).filter (listed n S)
def cut (e : D) : Slot := (false,e.1,e.2-e.1)
def back (i : Nat) : Slot := (true,i,2)
def bank (n : Nat) (S : List D) := S.map cut ++ (returns n S).map back
def allowed (n : Nat) (t : Slot) := valid n t.1 t.2.1 t.2.2
theorem cycle (n i : Nat) (hi : i<n) : next n i<n ∧ prev n i<n ∧
    next n (prev n i)=i ∧ prev n (next n i)=i := by
  unfold next prev
  split <;> split <;> (repeat' first | split | constructor) <;> omega
theorem forward (n i : Nat) (hn : 7≤n) (hi : i<n) :
    start (d n i)=i ∧ proper n (d n i) ∧ three n (d n i)=true := by
  simp only [d,start,proper,Frieze.diagonal,three]
  split <;> simp <;> omega
theorem backward (n : Nat) (e : D) (p : proper n e) (s : three n e=true) :
    start e<n ∧ d n (start e)=e := by
  obtain ⟨i,j⟩ := e
  simp only [proper,Frieze.diagonal,three,decide_eq_true_eq,start,d] at *
  split <;> split <;> simp <;> omega
theorem unique (n : Nat) (hn : 7≤n) :
    ((List.range n).map (d n)).Nodup := by
  apply Strata.nodup_map _ _ List.nodup_range
  intro i hi j hj e
  exact ((forward n i hn (List.mem_range.mp hi)).1.symm.trans (congrArg start e)).trans
    (forward n j hn (List.mem_range.mp hj)).1
theorem triples (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (S.filter (three n)).Perm (((List.range n).filter (pick n S)).map (d n)) := by
  have h : (((List.range n).filter (pick n S)).map (d n)).Nodup :=
    (unique n hn).sublist (List.Sublist.map _ List.filter_sublist)
  apply (List.perm_ext_iff_of_nodup (f.1.sublist List.filter_sublist) h).mpr
  intro e
  simp only [List.mem_filter,List.mem_map,List.mem_range,pick,List.contains_iff_mem]
  constructor
  · rintro ⟨m,s⟩
    have a := backward n e (f.2 e m) s
    exact ⟨_,⟨a.1,by rwa [a.2]⟩,a.2⟩
  · rintro ⟨i,⟨hi,m⟩,rfl⟩
    exact ⟨m,(forward n i hn hi).2.2⟩
end Span
end
section
-- Bank
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Bank
theorem perm (n : Nat) : ((List.range n).map (prev n)).Perm (List.range n) := by
  have h : ((List.range n).map (prev n)).Nodup := by
    apply Strata.nodup_map _ _ List.nodup_range
    intro i hi j hj e
    have a := (cycle n i (List.mem_range.mp hi)).2.2.1
    rwa [e,(cycle n j (List.mem_range.mp hj)).2.2.1,eq_comm] at a
  apply (List.perm_ext_iff_of_nodup h List.nodup_range).mpr
  intro i
  simp only [List.mem_map,List.mem_range]
  exact ⟨fun ⟨j,hj,e⟩ => by rw [←e];exact (cycle n j hj).2.1,
    fun hi => ⟨_,(cycle n i hi).1,(cycle n i hi).2.2.2⟩⟩
theorem size (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (returns n S).length=(S.filter (three n)).length+r n S ∧
    r n S≤(S.filter (three n)).length ∧ (bank n S).length≤3*S.length := by
  have h := (triples n hn S f).length_eq
  rw [List.length_map] at h
  have t (J : List Nat) :
      (J.filter (listed n S)).length = ((J.map (prev n)).filter (pick n S)).length +
        (J.filter (entering n S)).length := by
    induction J with
    | nil => simp
    | cons i J ih =>
      cases a : pick n S i <;> cases b : pick n S (prev n i) <;>
        simp only [List.map_cons,List.filter_cons] <;>
        simp [listed,entering,a,b] at * <;> omega
  have a := t (List.range n)
  rw [((perm n).filter (pick n S)).length_eq,←h] at a
  have b : r n S≤(S.filter (three n)).length := by
    rw [h]
    apply List.Nodup.length_le_of_subset (List.nodup_range.sublist List.filter_sublist)
    intro i hi
    simp [entering] at hi
    simp [hi]
  have c : (S.filter (three n)).length≤S.length := List.length_filter_le _ _
  change (returns n S).length = _ + r n S at a
  refine ⟨a,b,?_⟩
  simp only [bank,List.length_append,List.length_map]
  omega
theorem proper_cut (n : Nat) (e : D) (h : proper n e) : allowed n (Span.cut e) := by
  unfold proper Frieze.diagonal at h
  simp [allowed,Span.cut,valid]
  omega
theorem original (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    (bank n S).Nodup ∧ ∀ t ∈ bank n S, allowed n t := by
  constructor
  · rw [bank,List.nodup_append]
    refine ⟨Strata.nodup_map _ _ f.1 ?_,
      Strata.nodup_map _ _ (List.nodup_range.sublist List.filter_sublist) ?_,?_⟩
    · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
      have s := f.2 _ hi
      have t := f.2 _ hj
      simp only [proper,Frieze.diagonal,Span.cut,Prod.mk.injEq] at *
      omega
    · simp [back]
    · simp [Span.cut,back]
  · intro t m
    simp only [bank,List.mem_append,List.mem_map] at m
    rcases m with ⟨e,h,rfl⟩|⟨i,h,rfl⟩
    · exact proper_cut n _ (f.2 _ h)
    · have i' := List.mem_range.mp (List.mem_filter.mp h).1
      simp [allowed,back,valid,i'];omega
end Bank
end
section
-- Reading
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Reading
variable {R : Type} [Field R]
noncomputable def sees (x : Frame R) (t : Slot) (w : List R) :=
  event x t.1 t.2.1 (t.2.1+t.2.2) w
noncomputable def ordinary (x : Frame R) (e : D) := link x false e.1 e.2
theorem direct (x : Frame R) (n : Nat) (e : D) (p : proper n e) :
    sees x (Span.cut e)=event x false e.1 e.2 := by
  unfold proper Frieze.diagonal at p
  funext w
  simp only [sees,Span.cut,show e.1+(e.2-e.1)=e.2 by omega]
theorem other (x : Frame R) (n : Nat) (e : D) (p : proper n e) (s : three n e=false)
    (w : List R) (len : w.length=n) :
    sees x (Span.cut e) w=ordinary x e w := by
  rw [direct x n e p]
  simp [three] at s
  simp [event,ordinary,len,s]
theorem oriented (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n)
    (w : List R) (len : w.length=n) :
    sees x (Span.cut (d n i)) w=event x false i (i+3) w ∧
    ordinary x (d n i) w=link x false i (i+3) w := by
  rw [direct x n _ (forward n i hn hi).2.1]
  unfold ordinary d
  split
  · exact ⟨rfl,rfl⟩
  · have e : i+3=i+3-n+w.length := by omega
    dsimp only
    constructor
    · exact (Pivot.reverse_event x w (i+3-n) i false).symm.trans (by rw [←e])
    · exact (exchange x false _ _ w).trans (by
        unfold link
        exact congrArg (gate false (vertex x w i))
          ((turn_eq x w (i+3-n)).symm.trans (by rw [←e])))
theorem following (x : Frame R) (n i : Nat) (hi : i<n) (w : List R) (len : w.length=n) :
    ret x (next n i) w=ret x (i+1) w := by
  unfold next
  split
  · rfl
  · exact (Pivot.reverse_ret x w 0).symm.trans (by rw [show 0+w.length=i+1 by omega])
theorem triple (x : Frame R) (n i : Nat) (hn : 7≤n) (hi : i<n)
    (w : List R) (len : w.length=n) (sw : solution w) :
    ordinary x (d n i) w=true ↔ sees x (Span.cut (d n i)) w=true ∨
      ret x i w=true ∨ ret x (next n i) w=true := by
  have z := oriented x n i hn hi w len
  have g : ret x i w=true ∨ ret x (i+1) w=true → link x false i (i+3) w=true := by
    intro h
    rw [←Orbit.read x false i 3 w sw (by omega)]
    exact Correction.force x w sw (by omega) i (by omega) h
  rw [z.1,z.2,following x n i hi w len]
  simp only [event,show i+w.length≠i+3+3 by omega,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte]
  grind
end Reading
end
section
-- Replace
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading
namespace Replace
variable {R : Type} [Field R]
theorem from_word (x : Frame R) (e : D) (w : List R) (p : proper w.length e) :
    ordinary x e w=Arcs.flag w e := by
  obtain ⟨i,j⟩ := e
  simp only [proper,Frieze.diagonal] at p
  have a : (ArcCounts.shift w i).take (j-i) =
      w[i]'(by omega) :: Arcs.middle w (i,j) := by
    rw [ArcCounts.shift,List.take_append_of_le_length (by simp;omega),
      List.drop_eq_getElem_cons (show i<w.length by omega)]
    change _ = _ :: (w.drop (i+1)).take (j-i-1)
    rw [show j-i=j-i-1+1 by omega,List.take_succ_cons,Nat.add_sub_cancel]
  change link x false i j w=_
  have q := (Around.interpretation x w i (j-i) (by omega) (by omega)).1
  rw [show i+(j-i)=j by omega,a] at q
  simp only [link,vertex,Nat.mod_eq_of_lt (show i<w.length by omega),Nat.mod_eq_of_lt p.2.1,
    gate,Bool.false_eq_true,↓reduceIte,q]
  apply Bool.eq_iff_iff.mpr
  unfold edge Arcs.flag
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [(Around.entries x _).1,K,M,mul,step]
  rw [show -((M (Arcs.middle w (i,j))).a * -1 + (M (Arcs.middle w (i,j))).b * 0)=
    (M (Arcs.middle w (i,j))).a by grind]
theorem residual (n : Nat) (S : List D) (e : D) (m : e ∈ S) :
    Span.cut e ∈ bank n S := List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
theorem put (n : Nat) (S : List D) (i : Nat) (hi : i<n) (h : listed n S i=true) :
    back i ∈ bank n S := List.mem_append_right _
      (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,h⟩,rfl⟩)
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (S : List D) (f : family n S)
    (w : List R) (len : w.length=n) (sw : solution w) :
    (bank n S).any (fun t => sees x t w)=S.any (Arcs.flag w) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  have eq (e : D) (m : e ∈ S) := from_word x e w (by rw [len];exact f.2 _ m)
  constructor
  · rintro ⟨t,m,h⟩
    simp only [bank,List.mem_append,List.mem_map] at m
    rcases m with ⟨e,k,rfl⟩|⟨i,k,rfl⟩
    · rw [direct x n e (f.2 _ k)] at h
      exact ⟨e,k,(eq _ k).symm.trans (forget _ _ _ _ _ h)⟩
    · simp only [Span.returns,List.mem_filter,List.mem_range,listed,pick,List.contains_iff_mem,Bool.or_eq_true] at k
      change ret x i w=true at h
      obtain ⟨hi,y|y⟩ := k
      · exact ⟨_,y,(eq _ y).symm.trans ((triple x n i hn hi w len sw).mpr (.inr (.inl h)))⟩
      · have a := cycle n i hi
        exact ⟨_,y,(eq _ y).symm.trans ((triple x n _ hn a.2.1 w len sw).mpr
          (.inr (.inr (by rwa [a.2.2.1]))))⟩
  · rintro ⟨e,m,h⟩
    rw [←eq _ m] at h
    by_cases s : three n e=true
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i<n ∧ d n i=e := ⟨_,backward n e (f.2 _ m) s⟩
      rcases (triple x n i hn hi w len sw).mp h with a|a|a
      · exact ⟨_,residual n S _ m,a⟩
      · exact ⟨_,put n S i hi (by simp [listed,pick,m]),a⟩
      · have z := cycle n i hi
        exact ⟨_,put n S _ z.1 (by simp [listed,pick,z.2.2.2,m]),a⟩
    · exact ⟨_,residual n S _ m,(other x n e (f.2 _ m) (Bool.eq_false_iff.mpr s) w len).trans h⟩
end Replace
end
section
-- SlotRate
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading
namespace SlotRate
def weight (n : Nat) (t : Slot) : Int :=
  if t.1=true ∨ t.2.2=3 ∨ t.2.2+3=n then 1 else 2
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
theorem congruent (n : Nat) (f g : List R → Bool)
    (e : ∀ w, w.length=n → solution w → f w=g w) :
    number l n f=number l n g := by
  rw [Sample.measure,Sample.measure,weigh,weigh]
  apply congr_total
  intro w m
  by_cases s : solution w
  · rw [e w (Splice.size l _ w m) s]
  · simp [hit,s]
include nd full odd hp
theorem short (x : Frame R) (n i j : Nat) (hn : 7≤n)
    (h : Frieze.diagonal n i j) (s : j=i+3 ∨ i+n=j+3) :
    Sizes.near ((l.length:Int)*((l.length:Int)*number l n (event x false i j)-count l n))
      (176*count l n) := by
  unfold Frieze.diagonal at h
  rcases s with h1|h1
  · rw [h1]
    exact Correction.original l nd full odd hp x n i hn (by omega)
  · have e : number l n (event x false i j)=number l n (event x false j (j+3)) := by
      apply congruent
      intro w len _
      rw [show j+3=i+w.length by omega,Pivot.reverse_event]
    rw [e]
    exact Correction.original l nd full odd hp x n j hn (by omega)
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (t : Slot) (p : allowed n t) :
    let T := count l n
    let q : Int := l.length
    let v := number l n (sees x t)
    q*v≤32*T ∧ Sizes.near (q*(q*v-weight n t*T)) (176*T) := by
  have pos := (Sizes.estimate l nd full odd hp x n (by omega)).2.1
  rcases t with ⟨r,i,a⟩
  change valid n r i a at p
  obtain ⟨hi,ha,ka,pr⟩ := p
  cases r with
  | true =>
    simp at pr
    subst a
    have z := ((Single.return_rate l nd full odd hp x i n hi (by omega)).2 hn)
    have e : number l n (sees x (true,i,2))=number l n (Y x i) :=
      congruent _ _ _ _ (fun w len sw => (Orbit.read x true i 2 w sw (by omega)).symm)
    dsimp only
    rw [e,show weight n (true,i,2)=1 by simp [weight],Int.one_mul]
    unfold Sizes.near at *
    omega
  | false =>
    simp at pr
    have z := Single.chord_rate l nd full odd hp x i a (n-a) (by omega) ha (by omega)
    dsimp only at z
    rw [show a+(n-a)=n by omega] at z
    have e (w : List R) (len : w.length=n) (sw : solution w) :
        E x i a w=link x false i (i+a) w := Orbit.read x false i a w sw (by omega)
    have u : number l n (sees x (false,i,a)) ≤ number l n (E x i a) := by
      apply bound_by l nd full
      intro w len sw h
      rw [e w len sw]
      exact forget x false i (i+a) w h
    refine ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left u (by omega)) z.2.1,?_⟩
    by_cases s : a=3 ∨ a+3=n
    · rw [show weight n (false,i,a)=1 by simp [weight,s],Int.one_mul]
      exact short l nd full odd hp x n i (i+a) hn (by unfold Frieze.diagonal;omega) (by omega)
    · have k := z.2.2 hn
      have r : number l n (sees x (false,i,a))=number l n (E x i a) := by
        apply congruent
        intro w len sw
        rw [e w len sw]
        change event x false i (i+a) w=_
        simp [event,show a≠3 by omega,show i+w.length≠i+a+3 by omega]
      rw [show Errors.coeff a (n-a)=2 by unfold Errors.coeff;split <;> omega] at k
      rw [r,show weight n (false,i,a)=2 by simp [weight,s]]
      unfold Sizes.near at *
      omega
end SlotRate
end
section
-- Intensity
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading SlotRate
namespace Intensity
theorem cuts (n : Nat) (S : List D) (f : ∀ e ∈ S, proper n e) :
    total (S.map Span.cut) (weight n)=2*(S.length:Int)-((S.filter (three n)).length:Int) := by
  induction S with
  | nil => simp [total]
  | cons e S ih =>
    have h := f e (by simp)
    unfold proper Frieze.diagonal at h
    have eq : weight n (Span.cut e) = if three n e then 1 else 2 := by
      simp only [weight,Span.cut,three,decide_eq_true_eq]
      grind
    have t := ih (fun a ha => f a (List.mem_cons_of_mem _ ha))
    change weight n (Span.cut e)+total (S.map Span.cut) _ = _
    rw [t,eq,List.filter_cons,List.length_cons]
    cases three n e <;> simp <;> omega
theorem backs (n : Nat) (J : List Nat) : total (J.map back) (weight n)=(J.length:Int) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    change 1+total (J.map back) _=_
    rw [ih,List.length_cons]
    omega
theorem total_weight (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    total (bank n S) (weight n)=L n S := by
  have z := (Bank.size n hn S f).1
  rw [bank,show ∀ U V, total (U++V) (weight n)=total U (weight n)+total V (weight n) by
    intros;simp [total],cuts _ _ f.2,backs,z,L]
  omega
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem sum (x : Frame R) (n : Nat) (hn : 7≤n) (J : List Slot)
    (p : ∀ t ∈ J, allowed n t) :
    let T := count l n
    let q : Int := l.length
    Sizes.near (q*(q*total J (fun t => number l n (sees x t))-total J (weight n)*T))
      (176*(J.length:Int)*T) := by
  induction J with
  | nil => simp [total,Sizes.near]
  | cons t J ih =>
    have k := ih (fun u h => p u (List.mem_cons_of_mem _ h))
    have z := (SlotRate.original l nd full odd hp x n hn t (p _ (by simp))).2
    dsimp only
    rw [List.length_cons,Int.natCast_add,Int.natCast_one]
    change Sizes.near ((l.length:Int)*((l.length:Int)*(number l n (sees x t)+total J (fun u => number l n (sees x u)))-
      (weight n t+total J (weight n))*count l n)) _
    unfold Sizes.near at *
    constructor <;> grind
theorem original (x : Frame R) (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    let T := count l n
    let q : Int := l.length
    Sizes.near (q*(q*total (bank n S) (fun t => number l n (sees x t))-(L n S:Int)*T))
      (528*(S.length:Int)*T) := by
  have z := sum l nd full odd hp x n hn (bank n S) (Bank.original n hn S f).2
  dsimp only at z ⊢
  rw [total_weight n hn S f] at z
  have b := (Bank.size n hn S f).2.2
  have e := Int.mul_le_mul_of_nonneg_right
    (show 176*((bank n S).length:Int)≤528*(S.length:Int) by omega)
    (Int.le_of_lt (Sizes.estimate l nd full odd hp x n (by omega)).2.1)
  unfold Sizes.near at *
  omega
end Intensity
end
section
-- Layout
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Layout
theorem full (n : Nat) (hn : 7≤n) :
    family n (Diagonals.testList n) ∧ r n (Diagonals.testList n)=0 ∧
    L n (Diagonals.testList n)=n*(n-3) := by
  have h (i : Nat) (hi : i<n) : pick n (Diagonals.testList n) i=true := by
    exact List.contains_iff_mem.mpr ((Diagonals.exact_tests n _ _).mpr (forward n i hn hi).2.1)
  have e : r n (Diagonals.testList n)=0 := by
    unfold r
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro i hi
    simp [entering,h _ (cycle n i (List.mem_range.mp hi)).2.1]
  refine ⟨⟨Diagonals.no_repetition n,?_⟩,e,?_⟩
  · rintro ⟨i,j⟩ m
    exact (Diagonals.exact_tests n i j).mp m
  · rw [L,e,Diagonals.size n (by omega)]
    have u : n*(n-3)%2=0 := by
      rw [Nat.mul_mod]
      have a : n%2=0 ∨ (n-3)%2=0 := by omega
      rcases a with a|a <;> simp [a]
    omega
theorem two (n i j : Nat) (hn : 7≤n) (hi : i<n) (hj : j<n) (ne : i≠j) :
    family n [d n i,d n j] ∧
    L n [d n i,d n j]=(if prev n i=j ∨ prev n j=i then 5 else 6) := by
  have inj (a b : Nat) (ha : a<n) (hb : b<n) : d n a=d n b ↔ a=b := by
    constructor
    · intro e
      exact ((forward n a hn ha).1.symm.trans (congrArg start e)).trans (forward n b hn hb).1
    · exact congrArg _
  constructor
  · refine ⟨by simp [inj i j hi hj,ne],?_⟩
    intro e he
    simp at he
    rcases he with rfl|rfl
    · exact (forward n i hn hi).2.1
    · exact (forward n j hn hj).2.1
  let S := [d n i,d n j]
  have test (k : Nat) (hk : k<n) : pick n S k=true ↔ k=i ∨ k=j := by
    simp [pick,S,inj k i hk hi,inj k j hk hj]
  have e : ((List.range n).filter (entering n S)).Perm ([i,j].filter (entering n S)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.sublist List.filter_sublist)
        (List.Nodup.sublist List.filter_sublist (by simp [ne]))).mpr
    intro k
    simp only [List.mem_filter,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun h => ⟨(test k h.1).mp (Bool.and_eq_true_iff.mp h.2).1,h.2⟩,
      fun h => ⟨by rcases h.1 with rfl|rfl <;> assumption,h.2⟩⟩
  have a := test (prev n i) (cycle _ _ hi).2.1
  have b := test (prev n j) (cycle _ _ hj).2.1
  have z : prev n i≠i ∧ prev n j≠j ∧ ¬(prev n i=j ∧ prev n j=i) := by
    unfold prev;split <;> split <;> omega
  change 2*S.length+((List.range n).filter (entering n S)).length=_
  rw [e.length_eq,show S.length=2 by rfl]
  have u := (test i hi).mpr (.inl rfl)
  have v := (test j hj).mpr (.inr rfl)
  simp only [List.filter_cons,entering,u,v,Bool.true_and,List.filter_nil,Bool.not_eq_true']
  grind
end Layout
end
section
-- Windows
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span
namespace Windows
def points (n : Nat) (S : List D) :=
  (List.range n).filter (fun i => S.any (fun e => decide (i=e.1 ∨ i=e.2)))
def m (n : Nat) (S : List D) := (points n S).length
def long (n : Nat) (t : Slot) := decide (t.1=false ∧ 10≤t.2.2 ∧ t.2.2+10≤n)
def close (n i j : Nat) : Prop :=
  (i≤j+4 ∧ j≤i+4) ∨ i+n≤j+4 ∨ j+n≤i+4
noncomputable def near (n : Nat) (t u : Slot) := decide (
  close n t.2.1 u.2.1 ∨ close n t.2.1 (u.2.1+u.2.2) ∨
  close n (t.2.1+t.2.2) u.2.1 ∨ close n (t.2.1+t.2.2) (u.2.1+u.2.2))
theorem pair (n : Nat) (S : List D) (f : family n S) (e : D) (h : e ∈ S) :
    e.1 ∈ points n S ∧ e.2 ∈ points n S := by
  have p := f.2 _ h
  unfold proper Frieze.diagonal at p
  exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),List.any_eq_true.mpr
    ⟨e,h,_root_.decide_eq_true (.inl rfl)⟩⟩,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    List.any_eq_true.mpr ⟨e,h,_root_.decide_eq_true (.inr rfl)⟩⟩⟩
theorem nonempty (n : Nat) (S : List D) (f : family n S) (h : S≠[]) : 1≤m n S := by
  obtain ⟨e,u⟩ := List.exists_mem_of_ne_nil S h
  exact List.length_pos_of_mem (pair n S f e u).1
theorem cart {A B : Type} (X : List A) (Y : List B) :
    (Strata.cart X Y).length=X.length*Y.length := by
  induction X with
  | nil => simp [Strata.cart]
  | cons x X ih =>
    simp only [Strata.cart,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega
def around (n i : Nat) := ((List.range 9).map (fun t => (i+(n-4)+t)%n))
def window (n : Nat) (t : Slot) := around n t.2.1 ++ around n (t.2.1+t.2.2)
theorem member (n i j : Nat) (hn : 7≤n) (hi : i<n) (hj : j<n) (h : close n i j) :
    j ∈ around n i := by
  simp only [around,List.mem_map,List.mem_range]
  unfold close at h
  rcases h with h|h|h
  · refine ⟨j+4-i,by omega,?_⟩
    rw [show i+(n-4)+(j+4-i)=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  · refine ⟨j+4-(i+n),by omega,?_⟩
    rw [show i+(n-4)+(j+4-(i+n))=j by omega,Nat.mod_eq_of_lt hj]
  · refine ⟨j+n+4-i,by omega,?_⟩
    rw [show i+(n-4)+(j+n+4-i)=j+n+n by omega,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
theorem endpoints (n : Nat) (S : List D) (f : family n S) (t : Slot) (h : t ∈ bank n S)
    (g : long n t=true) :
    t.2.1 ∈ points n S ∧ t.2.1+t.2.2 ∈ points n S ∧ t.2.1+t.2.2<n := by
  simp only [bank,List.mem_append,List.mem_map] at h
  rcases h with ⟨e,k,rfl⟩|⟨i,k,rfl⟩
  · have p := f.2 _ k
    unfold proper Frieze.diagonal at p
    simp only [Span.cut,show e.1+(e.2-e.1)=e.2 by omega]
    exact ⟨(pair n S f e k).1,(pair n S f e k).2,p.2.1⟩
  · simp [long,back] at g
end Windows
end
section
-- Omitted
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Windows
namespace Omitted
noncomputable def touching (n : Nat) (t : Slot) (S : List D) :=
  (bank n S).filter (fun u => long n u && Windows.near n t u)
theorem original (n : Nat) (hn : 7≤n) (S : List D) (f : family n S)
    (t : Slot) (ht : t ∈ bank n S) (lt : long n t=true) :
    (touching n t S).length ≤ 36*m n S := by
  let V := window n t
  let P := points n S
  let A := (Strata.cart V P).map Span.cut ++ (Strata.cart P V).map Span.cut
  have r : A.length=36*m n S := by
    simp only [A,List.length_append,List.length_map,cart,V,window,around,List.length_range,
      P,←show m n S=(points n S).length from rfl]
    omega
  rw [←r]
  apply List.Nodup.length_le_of_subset ((Bank.original n hn S f).1.sublist List.filter_sublist)
  intro u hu
  obtain ⟨h,q⟩ := List.mem_filter.mp hu
  obtain ⟨g,k⟩ := Bool.and_eq_true_iff.mp q
  have e := (endpoints n S f t ht lt).2.2
  obtain ⟨a,b,c⟩ := endpoints n S f u h g
  have inw : u.2.1 ∈ V ∨ u.2.1+u.2.2 ∈ V := by
    simp only [V,window,List.mem_append]
    obtain h1|h2|h3|h4 := (show close n t.2.1 u.2.1 ∨ close n t.2.1 (u.2.1+u.2.2) ∨
      close n (t.2.1+t.2.2) u.2.1 ∨ close n (t.2.1+t.2.2) (u.2.1+u.2.2) from _root_.of_decide_eq_true k)
    · exact .inl (.inl (member n _ _ hn (by omega) (by omega) h1))
    · exact .inr (.inl (member n _ _ hn (by omega) c h2))
    · exact .inl (.inr (member n _ _ hn e (by omega) h3))
    · exact .inr (.inr (member n _ _ hn e c h4))
  have recov : Span.cut (u.2.1,u.2.1+u.2.2)=u := by
    simp [long] at g
    simp [Span.cut,←g.1]
  rcases inw with z|z
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,(Strata.cart_mem _ _ _ _).mpr ⟨z,b⟩,recov⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(Strata.cart_mem _ _ _ _).mpr ⟨a,z⟩,recov⟩)
def code (n : Nat) (z : Nat × Nat) : Slot :=
  if z.2<10 then (false,z.1,z.2) else if z.2<20 then (false,z.1,n-(z.2-10))
  else if z.2=20 then back z.1 else back (next n z.1)
theorem origin (n : Nat) (S : List D) (f : family n S) (i : Nat) (h : pick n S i=true) :
    i ∈ points n S := by
  have z := pair n S f (d n i) (List.contains_iff_mem.mp h)
  unfold d at z
  split at z
  · exact z.1
  · exact z.2
theorem short (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    ((bank n S).filter (fun t => !long n t)).length ≤ 22*m n S := by
  let X := (Strata.cart (points n S) (List.range 22)).map (code n)
  have r : X.length=22*m n S := by simp [X,cart,m,Nat.mul_comm]
  rw [←r]
  apply List.Nodup.length_le_of_subset ((Bank.original n hn S f).1.sublist List.filter_sublist)
  intro t h
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  simp only [bank,List.mem_append,List.mem_map] at u
  apply List.mem_map.mpr
  rcases u with ⟨e,k,rfl⟩|⟨i,k,rfl⟩
  · have z := f.2 _ k
    unfold proper Frieze.diagonal at z
    simp [long,Span.cut] at v
    have g := (pair n S f e k).1
    by_cases a : e.2-e.1<10
    · exact ⟨_,(Strata.cart_mem _ _ _ (e.2-e.1)).mpr ⟨g,List.mem_range.mpr (by omega)⟩,by simp [code,a,Span.cut]⟩
    · refine ⟨_,(Strata.cart_mem _ _ _ (10+(n-(e.2-e.1)))).mpr ⟨g,List.mem_range.mpr (by omega)⟩,?_⟩
      simp only [code,Span.cut]
      split <;> try omega
      split
      · congr 2;omega
      · omega
  · simp only [Span.returns,List.mem_filter,List.mem_range,listed,Bool.or_eq_true] at k
    obtain ⟨hi,y|y⟩ := k
    · exact ⟨_,(Strata.cart_mem _ _ _ 20).mpr ⟨origin n S f i y,List.mem_range.mpr (by decide)⟩,rfl⟩
    · exact ⟨_,(Strata.cart_mem _ _ _ 21).mpr ⟨origin n S f _ y,List.mem_range.mpr (by decide)⟩,
        congrArg back (cycle n i hi).2.2.1⟩
end Omitted
end
section
-- Exclude
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
namespace Exclude
variable {R : Type} [Field R]
noncomputable def noneOf (x : Frame R) (J : List Slot) (w : List R) :=
  !(J.any (fun t => sees x t w))
noncomputable def avoid (S : List D) (w : List R) := !S.any (Arcs.flag w)
noncomputable def both (x : Frame R) (t : Slot) (J : List Slot) (w : List R) :=
  sees x t w && noneOf x J w
theorem permute (x : Frame R) (J K : List Slot) (p : J.Perm K) :
    noneOf x J=noneOf x K := by
  funext w
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,p.mem_iff]
variable (l : List R) (n : Nat)
theorem step (x : Frame R) (t : Slot) (J : List Slot) :
    number l n (noneOf x (t::J))=number l n (noneOf x J)-number l n (both x t J) := by
  have q : number l n (noneOf x (t::J))+number l n (both x t J)=number l n (noneOf x J) := by
    simp only [number,Labelled.mass,←Distance.add]
    apply congr_total
    intro w _
    simp only [noneOf,both,List.any_cons]
    cases sees x t w <;> cases J.any (fun u => sees x u w) <;> decide
  omega
theorem sizes (nd : l.Nodup) (full : ∀ t, t ∈ l) (f : List R → Bool) :
    0≤number l n f ∧ number l n f≤count l n := by
  rw [←(sample l nd full n).2.1]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (List.length_filter_le _ _)⟩
theorem empty (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) :
    number l n (noneOf x [])=count l n := by
  rw [←(sample l nd full n).2.1,number]
  exact congrArg (fun L : List (List R) => (L.length:Int))
    (List.filter_eq_self.mpr (fun _ _ => rfl))
theorem word (x : Frame R) (hn : 7≤n) (S : List D) (f : family n S) (J : List Slot)
    (p : J.Perm (bank n S)) : number l n (noneOf x J)=number l n (avoid S) := by
  rw [permute _ _ _ p]
  exact SlotRate.congruent _ _ _ _ (fun w len sw =>
    congrArg Bool.not (Replace.original x n hn S f w len sw))
noncomputable def diff (x : Frame R) (t : Slot) (J : List Slot) :=
  (l.length:Int)^2*(count l n*number l n (both x t J)-number l n (sees x t)*number l n (noneOf x J))
theorem base (nd : l.Nodup) (full : ∀ t, t ∈ l) (x : Frame R) (t : Slot) :
    diff l n x t []=0 := by
  have e : both x t []=sees x t := by funext w;simp [both,noneOf]
  rw [diff,e,empty l n nd full,Int.mul_comm (count l n),Int.sub_self,Int.mul_zero]
theorem narrow (e f E F : Int) (h : Sizes.near e E) (k : Sizes.near f F) :
    Sizes.near (e+f) (E+F) := by unfold Sizes.near at *;omega
end Exclude
end
section
-- Change
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Exclude
namespace Change
variable {R : Type} [Field R] (l : List R) (n : Nat)
theorem algebra (p T a b c : Int) (ht : 0≤T) (hp : 0≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (ea : p*a≤32*T) (eb : p*b≤32*T) (ec : p^2*c≤3032*T) :
    Sizes.near (p^2*(a*b-T*c)) (4056*T^2) := by
  have u := Int.mul_le_mul ea eb (Int.mul_nonneg hp hb) (by omega)
  have v := Int.mul_le_mul_of_nonneg_left ec ht
  have r := Int.mul_nonneg (Int.mul_nonneg hp ha) (Int.mul_nonneg hp hb)
  have s := Int.mul_nonneg ht (Int.mul_nonneg (Int.pow_nonneg (m:=2) hp) hc)
  have q := Int.mul_nonneg ht ht
  unfold Sizes.near
  constructor <;> grind
theorem split (x : Frame R) (t u : Slot) (J : List Slot) :
    number l n (both x t (u::J))+number l n (fun w => sees x t w && both x u J w)=
      number l n (both x t J) := by
  simp only [number,Labelled.mass,←Distance.add]
  apply congr_total
  intro w _
  simp only [both,noneOf,List.any_cons]
  cases sees x t w <;> cases sees x u w <;> cases J.any (fun v => sees x v w) <;> decide
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n)
include nd full odd hp hn
theorem one (x : Frame R) (t u : Slot) (J : List Slot) (at' : allowed n t)
    (au : allowed n u) (ne : t≠u) :
    Sizes.near (diff l n x t (u::J)-diff l n x t J) (4056*(count l n)^2) := by
  have a := (SlotRate.original l nd full odd hp x n hn t at').1
  have b := Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full n (both x u J)
    (sees x u) (fun _ _ _ h => (Bool.and_eq_true_iff.mp h).1)) (show 0≤(l.length:Int) by omega))
    (SlotRate.original l nd full odd hp x n hn u au).1
  have ij := TwoEntries.original l nd full odd hp x n hn t.1 u.1 t.2.1 t.2.2 u.2.1 u.2.2 at' au
    (by rintro ⟨e,r,s⟩;exact ne (Prod.ext e (Prod.ext r s)))
  have c := Int.le_trans (Int.mul_le_mul_of_nonneg_left (bound_by l nd full n
    (fun w => sees x t w && both x u J w) _ (by
      intro w _ _ h
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1⟩)) (Int.pow_nonneg (by omega))) ij
  have g := algebra _ _ _ _ _ (Int.le_of_lt (Sizes.estimate l nd full odd hp x n (by omega)).2.1)
    (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) a b c
  have e := split l n x t u J
  have k := Exclude.step l n x u J
  unfold diff
  rw [k,show number l n (both x t (u::J))=number l n (both x t J)-
    number l n (fun w => sees x t w && both x u J w) by omega]
  unfold number
  unfold Sizes.near at g ⊢
  constructor <;> grind
theorem many (x : Frame R) (t : Slot) (U K : List Slot) (a : allowed n t)
    (h : ∀ u ∈ U, allowed n u ∧ t≠u) :
    Sizes.near (diff l n x t (U++K)-diff l n x t K) (4056*(U.length:Int)*(count l n)^2) := by
  induction U with
  | nil => simp [Sizes.near]
  | cons u U ih =>
    have g := h u (by simp)
    have z := narrow _ _ _ _ (one l n nd full odd hp hn x t u (U++K) a g.1 g.2)
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
    rw [List.cons_append,List.length_cons,Int.natCast_add,Int.natCast_one]
    unfold Sizes.near at *
    constructor <;> grind
end Change
end
section
-- Expense
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Exclude
namespace Expense
def price (n : Nat) (S : List D) (C : Int) (t : Slot) :=
  if long n t then C+146016*(m n S:Int) else 12168*(S.length:Int)
def sorted (n : Nat) (J : List Slot) :=
  J.Pairwise (fun t u => long n t=true → long n u=true)
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
def distant (C : Int) :=
  ∀ t J, allowed n t → long n t=true →
    (∀ u ∈ J, allowed n u ∧ long n u=true ∧ Windows.near n t u=false) →
    Sizes.near (diff l n x t J) (C*(count l n)^2)
theorem reindex (t : Slot) (K J : List Slot) (p : K.Perm J) :
    diff l n x t K=diff l n x t J := by
  have h : both x t K=both x t J := by funext w;rw [both,both,permute _ _ _ p]
  rw [diff,diff,h,permute _ _ _ p]
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S)
include nd full odd hp hn f
theorem short (t : Slot) (J : List Slot) (sub : t::J ⊆ bank n S) (ndj : (t::J).Nodup) :
    Sizes.near (diff l n x t J) (12168*(S.length:Int)*(count l n)^2) := by
  have a := (Bank.original n hn S f).2
  have z := Change.many l n nd full odd hp hn x t J [] (a t (sub (by simp)))
    (fun u h => ⟨a u (sub (List.mem_cons_of_mem _ h)),by rintro rfl;exact (List.nodup_cons.mp ndj).1 h⟩)
  rw [List.append_nil,base _ _ nd full,Int.sub_zero] at z
  have k := ndj.length_le_of_subset sub
  rw [List.length_cons] at k
  have b := (Bank.size n hn S f).2.2
  have e := Int.mul_le_mul_of_nonneg_right
    (show 4056*(J.length:Int)≤12168*(S.length:Int) by omega)
    (show 0≤(count l n)^2 by have := (Sizes.estimate l nd full odd hp x n (by omega)).2.1;exact Int.pow_nonneg (by omega))
  unfold Sizes.near at *
  omega
theorem estimate (t : Slot) (J : List Slot) (sub : t::J ⊆ bank n S) (ndj : (t::J).Nodup)
    (ord : long n t=true → ∀ u ∈ J, long n u=true)
    (C : Int) (far : distant l n x C) :
    Sizes.near (diff l n x t J) (price n S C t*(count l n)^2) := by
  unfold price
  split
  · rename_i ht
    let U := J.filter (Windows.near n t)
    let K := J.filter (fun u => !Windows.near n t u)
    have p : (U++K).Perm J := List.filter_append_perm _ _
    have b := (Bank.original n hn S f).2
    have a := b t (sub (by simp))
    have fj (u : Slot) (h : u ∈ J) : allowed n u := b u (sub (List.mem_cons_of_mem _ h))
    have z := Change.many l n nd full odd hp hn x t U K a (by
      intro u h
      have e := (List.mem_filter.mp h).1
      exact ⟨fj u e,by rintro rfl;exact (List.nodup_cons.mp ndj).1 e⟩)
    rw [reindex _ _ _ _ _ _ p] at z
    have o := far t K a ht (by
      intro u h
      obtain ⟨e,g⟩ := List.mem_filter.mp h
      exact ⟨fj u e,ord ht u e,by simpa using g⟩)
    have b1 : U ⊆ Omitted.touching n t S := by
      intro u h
      obtain ⟨e,g⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ e),Bool.and_eq_true_iff.mpr ⟨ord ht _ e,g⟩⟩
    have ulen := ((List.nodup_cons.mp ndj).2.sublist List.filter_sublist).length_le_of_subset b1
    change U.length≤_ at ulen
    have v := Omitted.original n hn S f t (sub (by simp)) ht
    have h0 : 0≤count l n := Int.le_of_lt (Sizes.estimate l nd full odd hp x n (by omega)).2.1
    have g := Int.mul_le_mul_of_nonneg_right (show 4056*(U.length:Int)≤146016*(m n S:Int) by omega)
      (Int.pow_nonneg (m:=2) h0)
    rw [Int.add_mul]
    unfold Sizes.near at z o ⊢
    omega
  · exact short l n x nd full odd hp hn S f t J sub ndj
end Expense
end
section
-- Charges
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense
namespace Charges
def schedule (n : Nat) (S : List D) :=
  (bank n S).filter (fun t => !long n t) ++ (bank n S).filter (long n)
theorem permutation (n : Nat) (S : List D) : (schedule n S).Perm (bank n S) :=
  List.perm_append_comm.trans (List.filter_append_perm (long n) _)
theorem order (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) :
    sorted n (schedule n S) := by
  have d := (Bank.original n hn S f).1
  apply List.pairwise_append.mpr
  refine ⟨(d.sublist List.filter_sublist).imp_of_mem ?_,(d.sublist List.filter_sublist).imp_of_mem ?_,?_⟩
  · intro t u ht _ _ h
    have g := (List.mem_filter.mp ht).2
    simp [h] at g
  · exact fun _ hu _ _ => (List.mem_filter.mp hu).2
  · exact fun _ _ _ hu _ => (List.mem_filter.mp hu).2
theorem formula (n : Nat) (S : List D) (C : Int) (J : List Slot) :
    total J (price n S C)=(C+146016*(m n S:Int))*
      ((J.filter (long n)).length:Int)+12168*(S.length:Int)*((J.filter (fun t => !long n t)).length:Int) := by
  induction J with
  | nil => simp [total]
  | cons t J ih =>
    change price n S C t+total J _=_
    rw [ih]
    cases e : long n t <;> simp [price,e] <;> grind
theorem cap (n : Nat) (hn : 7≤n) (S : List D) (f : family n S) (C : Int) (hC : 0≤C) :
    total (schedule n S) (price n S C) ≤ (3*C+705744)*(m n S:Int)*(S.length:Int) := by
  rw [formula,((permutation _ _).filter _).length_eq,((permutation _ _).filter _).length_eq]
  by_cases h : S=[]
  · subst S
    have a := (Bank.size n hn [] f).2.2
    have z : bank n []=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_nil] at a;omega)
    simp [z]
  have i := Windows.nonempty n S f h
  have u := Omitted.short n hn S f
  have y := (Bank.size n hn S f).2.2
  have j := List.length_filter_le (long n) (bank n S)
  have a := Int.mul_le_mul_of_nonneg_left (show (((bank n S).filter (long n)).length:Int)≤3*(S.length:Int) by omega)
    (show 0≤C+146016*(m n S:Int) by omega)
  have b := Int.mul_le_mul_of_nonneg_left
    (show (((bank n S).filter (fun t => !long n t)).length:Int)≤22*(m n S:Int) by omega)
    (show 0≤12168*(S.length:Int) by omega)
  have d := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤(m n S:Int) by omega)
    (Int.mul_nonneg hC (Int.natCast_nonneg S.length))
  grind
end Charges
end
section
-- Telescope
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Expense Exclude Charges
namespace Telescope
theorem plus {a b e k q r : Int} (h : Sizes.near a e) (g : Sizes.near b k)
    (u : 0≤q) (v : 0≤r) :
    Sizes.near (q*a+r*b) (q*e+r*k) := by
  apply Exclude.narrow
  · have l := Int.mul_le_mul_of_nonneg_left h.1 u
    rw [Int.mul_neg] at l
    exact ⟨l,Int.mul_le_mul_of_nonneg_left h.2 u⟩
  · have l := Int.mul_le_mul_of_nonneg_left g.1 v
    rw [Int.mul_neg] at l
    exact ⟨l,Int.mul_le_mul_of_nonneg_left g.2 v⟩
theorem loosen {a e k : Int} (h : Sizes.near a e) (g : e≤k) : Sizes.near a k := by
  unfold Sizes.near at *
  omega
variable {R : Type} [Field R] (l : List R) (n : Nat) (x : Frame R)
noncomputable def product (J : List Slot) :=
  (J.map (fun t => count l n-number l n (sees x t))).prod
noncomputable def error (J : List Slot) :=
  (l.length:Int)^2*(count l n*product l n x J-(count l n)^J.length*number l n (noneOf x J))
theorem identity (t : Slot) (J : List Slot) :
    error l n x (t::J)=(count l n-number l n (sees x t))*error l n x J+
      (count l n)^J.length*diff l n x t J := by
  simp only [error,product,diff,List.map_cons,List.prod_cons,List.length_cons,Int.pow_succ,Exclude.step]
  grind
variable (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
    (hn : 7≤n) (S : List D) (f : family n S) (C : Int) (hC : 0≤C) (far : distant l n x C)
include nd full odd hp hn f far
theorem induction_bound (J : List Slot) (h : J ⊆ bank n S) (d : J.Nodup) (o : sorted n J) :
    Sizes.near (error l n x J) (total J (price n S C)*(count l n)^(J.length+1)) := by
  have ht := Int.le_of_lt (Sizes.estimate l nd full odd hp x n (by omega)).2.1
  induction J with
  | nil => simp [error,product,Exclude.empty l n nd full,total,Sizes.near]
  | cons t J ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    have k := ih (fun _ m => h (List.mem_cons_of_mem t m)) (List.nodup_cons.mp d).2 b
    have q := Expense.estimate l n x nd full odd hp hn S f t J h d (fun g u m => a _ m g) C far
    have z := Exclude.sizes l n nd full (sees x t)
    have u := plus k q (Int.sub_nonneg_of_le z.2) (Int.pow_nonneg (m:=J.length) ht)
    have non : 0≤total J (price n S C)*(count l n)^(J.length+1) := by unfold Sizes.near at k;omega
    have g := Int.mul_nonneg z.1 non
    rw [identity]
    refine loosen u ?_
    change _≤(price n S C t+total J (price n S C))*(count l n)^(J.length+1+1)
    simp only [Int.pow_succ] at g ⊢
    grind
include hC
theorem of_distant :
    let J := schedule n S
    let T := count l n
    Sizes.near ((l.length:Int)^2*(T*product l n x J-T^J.length*number l n (avoid S)))
      ((3*C+705744)*(m n S:Int)*(S.length:Int)*T^(J.length+1)) := by
  have p := permutation n S
  have h := induction_bound l n x nd full odd hp hn S f C far _ p.subset
    ((Bank.original _ hn S f).1.perm p.symm) (order n hn S f)
  unfold error at h
  rw [Exclude.word l n x hn S f _ p] at h
  exact loosen h (Int.mul_le_mul_of_nonneg_right (cap n hn S f C hC)
    (Int.pow_nonneg (Int.le_of_lt (Sizes.estimate l nd full odd hp x n (by omega)).2.1)))
end Telescope
end
section
-- History
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
namespace History
variable {R : Type} [Field R]
abbrev H (R : Type) [Field R] := Nat → Frame R
def path (x : Frame R) (w : List R) : H R := fun i => run x (w.take i)
def cons (x : Frame R) (g : H R) : H R
  | 0 => x
  | i+1 => g i
def join (n : Nat) (g h : H R) : H R := fun i => if i<n then g i else h (i-n)
def respect (f : H R → Int) :=
  ∀ g h : H R, (∀ i, same (g i).x (h i).x) → f g=f h
noncomputable def walk (V : List (Frame R)) (x : Frame R) : Nat → (H R → Int) → Int
  | 0, f => f (fun _ => x)
  | n+1, f => total V (fun y => A x y*walk V y n (fun g => f (cons x g)))
theorem at_zero (V : List (Frame R)) (x : Frame R) (n : Nat) (f g : H R → Int)
    (h : ∀ u : H R, u 0=x → f u=g u) : walk V x n f=walk V x n g := by
  cases n with
  | zero => exact h _ rfl
  | succ n =>
    rw [walk,walk]
    apply congr_total
    intro y _
    have e : (fun u => f (cons x u))=(fun u => g (cons x u)) := funext (fun u => h _ rfl)
    rw [e]
theorem stable (V : List (Frame R)) (n : Nat) (f g : H R → Int)
    (h : ∀ u v : H R, (∀ i, same (u i).x (v i).x) → f u=g v) (x y : Frame R)
    (r : same x.x y.x) : walk V x n f=walk V y n g := by
  cases n with
  | zero => exact h _ _ (fun _ => r)
  | succ n =>
    rw [walk,walk]
    apply congr_total
    intro z _
    have e : (fun u => f (cons x u))=(fun u => g (cons y u)) := by
      funext u
      exact h _ _ (fun i => by cases i;exact r;exact Or.inl rfl)
    rw [e,Regular.sym x z,Regular.sym y z,show A z x=A z y from Regular.edge_ok z x y r]
theorem split (V : List (Frame R)) (x : Frame R) (a b : Nat) (f : H R → Int) :
    walk V x (a+b) f=walk V x a (fun g => walk V (g a) b (fun h => f (join a g h))) := by
  induction a generalizing x f with
  | zero =>
    have e (g h : H R) : join 0 g h=h := by funext i;simp [join]
    simp only [Nat.zero_add,walk,e]
  | succ a ih =>
    rw [Nat.succ_add,walk,walk]
    apply congr_total
    intro y _
    have e (g h : H R) : join (a+1) (cons x g) h=cons x (join a g h) := by
      funext i
      cases i <;> simp [join,cons]
    rw [ih]
    simp only [e,cons]
theorem unfold_raw (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (x : Frame R) (n : Nat) (f : H R → Int) (hf : respect f) :
    total (alphabet l n) (fun w => f (path x w))=walk V x n f := by
  induction n generalizing x f with
  | zero => simp [alphabet,total,walk,show path x []=(fun _ => x) by funext i;simp [path,run]]
  | succ n ih =>
    rw [Totals.expand,walk]
    have e (t : R) (w : List R) : path x (t::w)=cons x (path (stepV x t) w) := by
      funext i
      cases i <;> rfl
    have r : respect (fun g => f (cons x g)) := by
      intro u v h
      exact hf _ _ (fun i => by cases i;exact Or.inl rfl;exact h _)
    have q := Vertices.neighbours V hV l nd full x
      (fun y => walk V y n (fun g => f (cons x g))) (fun y z h => stable V _ _ _ r y z h)
    rw [mapped] at q
    refine Eq.trans ?_ q.symm
    apply congr_total
    intro t _
    simp only [e]
    exact ih _ _ r
end History
end
section
-- FoldWalk
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace FoldWalk
variable {R : Type} [Field R] (V : List (Frame R))
theorem scale (x : Frame R) (n : Nat) (a : Int) (f : H R → Int) :
    walk V x n (fun g => a*f g)=a*walk V x n f := by
  induction n generalizing x f with
  | zero => rfl
  | succ k ih =>
    rw [walk,walk,←Sieve.scale]
    apply congr_total
    intro y _
    rw [ih]
    ac_rfl
theorem exchange {B : Type} (J : List B) (x : Frame R) (n : Nat) (f : H R → B → Int) :
    walk V x n (fun g => total J (f g))=total J (fun b => walk V x n (fun g => f g b)) := by
  induction n generalizing x f with
  | zero => rfl
  | succ k ih =>
    rw [walk]
    simp only [show ∀ b, walk V x (k+1) (fun g => f g b) =
        total V (fun y => A x y*walk V y k (fun h => f (cons x h) b)) from fun _ => rfl]
    rw [Sieve.swap J]
    apply congr_total
    intro y _
    rw [ih,Sieve.scale]
theorem linear (x : Frame R) (n : Nat) (a b : Int) (f g : H R → Int) :
    walk V x n (fun u => a*f u-b*g u)=a*walk V x n f-b*walk V x n g := by
  induction n generalizing x f g with
  | zero => rfl
  | succ k ih =>
    rw [walk,walk,walk,←Sieve.distribute]
    apply congr_total
    intro y _
    rw [ih]
    grind
theorem mono (x : Frame R) (n : Nat) (f g : H R → Int)
    (h : ∀ u, f u≤g u) : walk V x n f≤walk V x n g := by
  induction n generalizing x f g with
  | zero => exact h _
  | succ k ih =>
    rw [walk,walk]
    apply Incident.compare
    intro y
    exact Int.mul_le_mul_of_nonneg_left (ih _ _ _ (fun u => h (cons x u))) (GapFactors.pos _ _)
variable (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem endpoint (x : Frame R) (n : Nat) (f : Frame R → Int) :
    walk V x (n+1) (fun g => f (g (n+1)))=total V (fun y => Kernel.pathsOf l (n+1) x y*f y) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [walk]
    simp only [cons,ih,←Sieve.scale]
    rw [Sieve.swap]
    apply congr_total
    intro y _
    have st : Segment.stable (fun z => Kernel.pathsOf l (k+1) z y) :=
      fun u v h => Distance.same_start l nd full odd _ _ _ _ h
    have t : total V (fun z => A x z*Kernel.pathsOf l (k+1) z y)=Kernel.pathsOf l (k+1+1) x y :=
      neighbours V hV l nd full x _ st
    rw [←t,Int.mul_comm,←Sieve.scale]
    apply congr_total
    intro z _
    ac_rfl
end FoldWalk
end
section
-- Closing
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace Closing
variable {R : Type} [Field R]
theorem last (x : Frame R) (w : List R) (n : Nat) (hn : 1≤n) (len : w.length=n) :
    bot (mat (run x w))=(path x w (n-1)).x ∧ edge (path x w n) (path x w (n-1))=true := by
  have e := List.take_succ_eq_append_getElem (l:=w) (i:=n-1) (by omega)
  rw [Nat.sub_add_cancel hn,List.take_of_length_le (by omega)] at e
  have h : run x w=stepV (path x w (n-1)) w[n-1] := by
    exact (congrArg (run x) e).trans (by rw [Around.append];rfl)
  rw [h,show path x w n=run x w by unfold path;rw [List.take_of_length_le (by omega)],h,swapped]
  constructor
  · simp only [stepV,bot,mat,Cuts.flip,Prod.ext_iff];grind
  · exact _root_.decide_eq_true (show sign _ from Or.inl (Farey.turn _ _))
noncomputable def hasEdge (x : Frame R) (t : R) (n : Nat) (f : H R → Int) (g : H R) :=
  f g * hit (g n==x) * hit (stepV x t==g (n-1))
theorem tag (x : Frame R) (t : R) (w : List R) (n : Nat) (hn : 1≤n) (len : w.length=n)
    (f : H R → Int) :
    f (path (Kernel.base x t) w)*hit (decide (solution w)) =
      hasEdge x t n f (path (Kernel.base x t) w) := by
  let y := Kernel.base x t
  have a : solution w ↔ agrees (mat (run y w)) (mat y) := by
    rw [twist_iff _ _ (ok y) (by rw [matrix];exact run_ok _ (ok y) _),matrix]
    simp only [solution,path_twist _ _ _ (ok y)]
  have b : same (bot (mat (run y w))) (bot (mat y)) ↔
      same (stepV x t).x (path y w (n-1)).x := by
    rw [(last y w n hn len).1]
    simp only [same,y,bot,mat,Kernel.base,Cuts.flip,Prod.ext_iff];grind
  have h : top (mat (run y w))=(path y w n).x := by
    unfold path
    rw [List.take_of_length_le (by omega)];rfl
  change f (path y w)*hit (decide (solution w)) =
    f (path y w)*hit (decide (same (path y w n).x x.x))*hit (decide (same (stepV x t).x (path y w (n-1)).x))
  simp only [hit,decide_eq_true_eq,a,agrees,b,h,show top (mat y)=x.x from rfl]
  split <;> split <;> split <;> grind
theorem stable (x : Frame R) (t : R) (n : Nat) (f : H R → Int) (hf : History.respect f) :
    History.respect (hasEdge x t n f) := by
  intro u v e
  have a : (u n==x)=(v n==x) := Orbit.gate_change x x _ _ true (Or.inl rfl) (e n)
  have b : (stepV x t==u (n-1))=(stepV x t==v (n-1)) :=
    Orbit.gate_change _ _ (stepV x t) (stepV x t) true (e _) (Or.inl rfl)
  rw [hasEdge,hasEdge,a,b,hf u v e]
variable (V : List (Frame R)) (hV : reps V) (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include hV nd full
theorem anchored_sum (x : Frame R) (t : R) (n : Nat) (hn : 1≤n)
    (f : H R → Int) (hf : History.respect f) :
    weigh l n (fun w => f (path (Kernel.base x t) w)) =
      total (alphabet l n) (fun w => hasEdge x t n f (path x w)) := by
  have e := stable x t n f hf
  rw [weigh,congr_total _ _ _ (fun w m => tag x t w n hn (size l n w m) f),
    unfold_raw V hV l nd full _ _ _ e,unfold_raw V hV l nd full _ _ _ e]
  exact History.stable V _ _ _ e _ _ (Or.inl rfl)
end Closing
end
section
-- Unpin
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Closing
namespace Unpin
variable {R : Type} [Field R]
noncomputable def trace (V : List (Frame R)) (n : Nat) (f : H R → Int) :=
  total V (fun x => walk V x n (fun g => f g*hit (g n==x)))
theorem stable (n : Nat) (x : Frame R) (f : H R → Int) (hf : History.respect f) :
    History.respect (fun g => f g*hit (g n==x)) := by
  intro u v e
  dsimp only
  rw [hf u v e,show (u n==x)=(v n==x) from Orbit.gate_change x x _ _ true (Or.inl rfl) (e n)]
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
include nd full
theorem forget (x : Frame R) (n : Nat) (hn : 1≤n) (w : List R) (len : w.length=n)
    (f : H R → Int) :
    total l (fun t => hasEdge x t n f (path x w))=f (path x w)*hit (path x w n==x) := by
  have a := Farey.single l nd full x (path x w (n-1))
  rw [mapped] at a
  unfold hasEdge
  rw [Sieve.scale,a]
  by_cases e : same (path x w n).x x.x
  · have b : edge x (path x w (n-1))=true :=
      (show edge x (path x w (n-1))=edge (path x w n) (path x w (n-1)) from
        (Orbit.gate_change _ _ (path x w (n-1)) (path x w (n-1)) false e (Or.inl rfl)).symm).trans
      (Closing.last x w n hn len).2
    rw [b,show hit true=1 from rfl,Int.mul_one]
  · have b : (path x w n==x)=false := decide_eq_false e
    simp [b,hit]
variable (V : List (Frame R)) (hV : reps V)
include hV
theorem original (n : Nat) (hn : 1≤n) (f : H R → Int) (hf : History.respect f)
    (M : Int) (hm : ∀ y : Frame R, weigh l n (fun w => f (path y w))=M) :
    (V.length:Int)*((l.length:Int)*M)=trace V n f := by
  rw [trace,Int.mul_comm,←Distance.const]
  apply congr_total
  intro x _
  have a (t : R) := (hm (Kernel.base x t)).symm.trans (anchored_sum V hV l nd full x t n hn f hf)
  rw [Int.mul_comm,←Distance.const,congr_total _ _ _ (fun t _ => a t),swap,
    ←unfold_raw V hV l nd full x n _ (stable _ _ f hf)]
  exact congr_total _ _ _ (fun w e => forget l nd full x n hn w (size l n w e) f)
end Unpin
end
section
-- OffsetView
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace OffsetView
def origin (n i : Nat) := if 5≤i then i-5 else i+n-5
def idx (n k u : Nat) := if k≤u then u-k else u+n-k
def left (t : Slot) := t.2.1
def right (t : Slot) := t.2.1+t.2.2
def good (n : Nat) (t : Slot) := allowed n t ∧ long n t=true
def off (n : Nat) (t : Slot) (J : List Slot) :=
    ∀ u ∈ J, good n u ∧ Windows.near n t u=false
def visible (b q : Nat) :=
  (q=0 ∨ 10≤q) ∧ (q≤10+b ∨ 20+b≤q)
theorem place (n k u : Nat) (hk : k<n) (hu : u<n) :
    idx n k u<n ∧ (k+idx n k u=u ∨ k+idx n k u=u+n) := by
  unfold idx;split <;> omega
theorem data (n : Nat) (t : Slot) (g : good n t) :
    t.1=false ∧ right t<n ∧ left t+10≤right t ∧ right t+10≤left t+n ∧
    origin n (left t)<n ∧ idx n (origin n (left t)) (left t)=5 ∧
    idx n (origin n (left t)) (right t)=5+t.2.2 := by
  obtain ⟨a,b⟩ := g
  simp [long] at b
  simp [allowed,valid,b.1] at a
  simp only [left,right,origin,idx,b.1]
  grind
theorem outside (n : Nat) (t : Slot) (h : good n t) (u : Nat) (hu : u<n)
    (a : ¬close n (left t) u) (c : ¬close n (right t) u) :
    visible (t.2.2-10) (idx n (origin n (left t)) u) := by
  obtain ⟨_,i,j,k,ho,_⟩ := data n t h
  have q := (place n _ _ ho hu).2
  have e : origin n (left t)+5=left t ∨ origin n (left t)+5=left t+n := by unfold origin;split <;> omega
  unfold close at a c
  unfold visible
  unfold right left at *
  omega
theorem ends (n : Nat) (t : Slot) (h : good n t) (J : List Slot) (p : off n t J)
    (u : Slot) (m : u ∈ J) :
    visible (t.2.2-10) (idx n (origin n (left t)) (left u)) ∧
    visible (t.2.2-10) (idx n (origin n (left t)) (right u)) := by
  obtain ⟨a,b⟩ := p u m
  obtain ⟨_,i,j,_⟩ := data n u a
  unfold Windows.near at b
  have b := _root_.of_decide_eq_false b
  change ¬(close n (left t) (left u) ∨ close n (left t) (right u) ∨
    close n (right t) (left u) ∨ close n (right t) (right u)) at b
  exact ⟨outside n t h _ (by omega) (fun z => b (.inl z)) (fun z => b (.inr (.inr (.inl z)))),
    outside n t h _ i (fun z => b (.inr (.inl z))) (fun z => b (.inr (.inr (.inr z))))⟩
end OffsetView
end
section
-- Expose
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace Expose
variable {R : Type} [Field R]
noncomputable def test (n k : Nat) (u : Slot) (g : H R) :=
  edge (g (idx n k (left u))) (g (idx n k (right u)))
noncomputable def clearOf (n k : Nat) (J : List Slot) (g : H R) :=
  !J.any (fun u => test n k u g)
def fixed (b : Nat) (f : H R → Int) :=
  ∀ g h : H R, (∀ i, visible b i → g i=h i) → f g=f h
theorem ext (n k : Nat) (J : List Slot) (g h : H R)
    (e : ∀ u ∈ J, test n k u g=test n k u h) :
    clearOf n k J g=clearOf n k J h := by
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨u,m,d⟩ => ⟨u,m,(e u m).symm.trans d⟩,fun ⟨u,m,d⟩ => ⟨u,m,(e u m).trans d⟩⟩
theorem support (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    fixed (R:=R) (t.2.2-10) (fun g => hit (clearOf n (origin n (left t)) J g)) := by
  intro a b e
  apply congrArg hit
  apply ext
  intro u m
  have i := ends n t v J h u m
  rw [test,test,e _ i.1,e _ i.2]
theorem stable (n k : Nat) (J : List Slot) :
    History.respect (R:=R) (fun g => hit (clearOf n k J g)) := by
  intro a b e
  apply congrArg hit
  apply ext
  intro u _
  exact Orbit.gate_change _ _ _ _ false (e _) (e _)
theorem view (x : Frame R) (w : List R) (sw : solution w) (n k u : Nat)
    (len : w.length=n) (hk : k<n) (hu : u<n) :
    same (path (visit x w k) (ArcCounts.shift w k) (idx n k u)).x (vertex x w u).x := by
  obtain ⟨b,a⟩ := place n k u hk hu
  unfold path
  rw [←advance x w k _ (by omega) (by omega)]
  have z := Orbit.entire x w sw (k+idx n k u) (by omega)
  rcases a with a|a
  · rw [a] at z ⊢ <;> assumption
  · rw [a,←len,turn_eq] at z
    rw [a,←len]
    exact z
theorem raw (x y : Frame R) (w : List R) (sw : solution w) (n k : Nat)
    (len : w.length=n) (hk : k<n) (u : Slot) (h : good n u) :
    test n k u (path y (ArcCounts.shift w k))=sees x u w := by
  have ⟨z,i,j,e,_⟩ := data n u h
  have a : test n k u (path y (ArcCounts.shift w k))=
      test n k u (path (visit x w k) (ArcCounts.shift w k)) := by
    let l := idx n k (left u)
    let r := idx n k (right u)
    have eq (v : Frame R) : test n k u (path v (ArcCounts.shift w k))=
        gate false (run v ((ArcCounts.shift w k).take l)) (run v ((ArcCounts.shift w k).take r)) := rfl
    rw [eq,eq]
    by_cases t : l≤r
    · rw [show r=l+(r-l) by omega,PairCounts.endpoints false y (visit x w k)]
    · have m (v z : Frame R) : gate false v z=gate false z v := swapped v z
      rw [m,m (run (visit x w k) _),show l=r+(l-r) by omega,PairCounts.endpoints false y (visit x w k)]
  have b : test n k u (path (visit x w k) (ArcCounts.shift w k))=link x false (left u) (right u) w :=
    Orbit.gate_change _ _ _ _ false (view x w sw n k _ len hk (by omega)) (view x w sw n k _ len hk i)
  rw [a,b]
  change _ = event x u.1 (left u) (right u) w
  simp [event,z,show right u≠left u+3 by omega,show left u+w.length≠right u+3 by omega]
end Expose
end
section
-- FrameLaw
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace FrameLaw
variable {R : Type} [Field R]
noncomputable def center (b : Nat) (g : H R) := A (g 5) (g (15+b))
theorem weighted (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (V : List (Frame R)) (hV : reps V)
    (n k : Nat) (hk : k<n) (f : H R → Int) (hf : History.respect f)
    (B : List R → Bool) (e : ∀ y w, w.length=n → solution w →
      f (path y (ArcCounts.shift w k))=hit (B w)) :
    (V.length:Int)*((l.length:Int)*number l n B)=Unpin.trace V n f := by
  apply Unpin.original l nd full V hV n (by omega) f hf
  intro y
  rw [←ArcCounts.rotate l k _ (by omega),Sample.measure,weigh,weigh]
  apply congr_total
  intro w m
  have len := size l n w m
  by_cases sw : solution w
  · rw [e y w len sw]
  · simp [hit,sw]
theorem original (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l) (V : List (Frame R)) (hV : reps V)
    (x : Frame R) (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    let f : H R → Int := fun g => hit (Expose.clearOf n (origin n (left t)) J g)
    Expose.fixed (t.2.2-10) f ∧ (∀ g, 0≤f g) ∧
    (V.length:Int)*((l.length:Int)*number l n (Exclude.noneOf x J))=Unpin.trace V n f ∧
    (V.length:Int)*((l.length:Int)*number l n (Exclude.both x t J))=
      Unpin.trace V n (fun g => center (t.2.2-10) g*f g) := by
  let k := origin n (left t)
  have ⟨_,_,j,_,hk,e,a⟩ := data n t v
  have u (y : Frame R) (w : List R) (len : w.length=n) (sw : solution w) :
      Expose.clearOf n k J (path y (ArcCounts.shift w k))=Exclude.noneOf x J w := by
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have d (r : Slot) (m : r ∈ J) := Expose.raw x y w sw _ k len hk r (h r m).1
    exact ⟨fun ⟨r,m,z⟩ => ⟨r,m,(d r m).symm.trans z⟩,fun ⟨r,m,z⟩ => ⟨r,m,(d r m).trans z⟩⟩
  refine ⟨Expose.support n t v J h,fun g => by dsimp only;unfold hit;split <;> decide,?_,?_⟩
  · exact weighted l nd full V hV n k hk _ (Expose.stable n k J) _
      (fun y w len sw => congrArg hit (u y w len sw))
  · apply weighted l nd full V hV n k hk
    · intro y z r
      have a' : center (t.2.2-10) y=center (t.2.2-10) z :=
        congrArg hit (Orbit.gate_change _ _ _ _ false (r 5) (r (15+(t.2.2-10))))
      exact congrArg (fun q => q*hit (Expose.clearOf n k J y)) a' |>.trans
        (congrArg (center (t.2.2-10) z * ·) (Expose.stable n k J y z r))
    intro y w len sw
    have d := Expose.raw x y w sw n k len hk t v
    unfold Expose.test at d
    unfold k at d
    unfold left right at j
    rw [e,a,show 5+t.2.2=15+(t.2.2-10) by omega] at d
    dsimp only [center,A]
    rw [d,u _ _ len sw,Exclude.both,GapFactors.hit_and]
end FrameLaw
end
section
-- Ten
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History
namespace Ten
variable {R : Type} [Field R]
noncomputable def weight (l : List R) (x y z : Frame R) :=
  Kernel.pathsOf l 5 x z*Kernel.pathsOf l 5 z y
variable (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (V : List (Frame R)) (hV : reps V)
include nd full odd hV
theorem original (x : Frame R) (f : H R → Int) (F : Frame R → Frame R → Int)
    (h : ∀ g : H R, g 0=x → f g=F (g 10) (g 5)) :
    walk V x 10 f=total V (fun y => total V (fun z => weight l x y z*F y z)) := by
  rw [at_zero V x 10 f (fun g => F (g 10) (g 5)) h,
      History.split V x 5 5]
  have e (g : H R) : walk V (g 5) 5 (fun h => F (join 5 g h 10) (join 5 g h 5))=
      total V (fun y => Kernel.pathsOf l 5 (g 5) y * F y (g 5)) := by
    rw [←FoldWalk.endpoint V hV l nd full odd (g 5) 4 (fun y => F y (g 5))]
    apply at_zero
    intro h a
    change F (h 5) (h 0)=F (h 5) (g 5)
    rw [a]
  simp only [e]
  rw [FoldWalk.exchange]
  apply congr_total
  intro y _
  rw [FoldWalk.endpoint V hV l nd full odd x 4 (fun z => Kernel.pathsOf l 5 z y*F y z)]
  apply congr_total
  intro z _
  rw [weight,Int.mul_assoc]
theorem mass (x y : Frame R) : total V (weight l x y)=Kernel.pathsOf l 10 x y := by
  have e := (Kernel.split l nd full V hV x 5 (by decide) (fun z => Kernel.pathsOf l 5 z y)
    (fun u v h => Distance.same_start l nd full odd _ _ _ _ h)).symm
  refine e.trans ?_
  change stepSum l x 5 (fun z => Mixing.walks (nb l) edge y (0+4) z) = _
  have eq (u : Frame R) (n : Nat) :
      stepSum l u n (fun z => Mixing.walks (nb l) edge y 4 z)=Mixing.walks (nb l) edge y (n+4) u := by
    induction n generalizing u with
    | zero => rw [Segment.zero]
    | succ n ih =>
      rw [Nat.add_comm n 1,combine,Segment.one]
      simp only [ih]
      rw [show 1+n+4=n+4+1 by omega];rfl
  exact eq _ _
end Ten
end
section
-- Boundary
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History OffsetView
namespace Boundary
variable {R : Type} [Field R]
def assemble (b : Nat) (g u h w : H R) := join 10 g (join b u (join 10 h w))
def span (b d : Nat) := 10+(b+(10+d))
noncomputable def outside (x : Frame R) (b d : Nat) (f : H R → Int) (u w : H R) :=
  f (assemble b (fun _ => x) u (fun _ => u b) w) * hit (w d==x)
def observation (b : Nat) (F : Frame R → Frame R → Int) (f : H R → Int) (g : H R) :=
  F (g 5) (g (15+b)) * f g
theorem visible_eq (b : Nat) (g u h w : H R) (x : Frame R) (a : g 0=x) (c : h 0=u b)
    (i : Nat) (v : visible b i) :
    assemble b g u h w i=assemble b (fun _ => x) u (fun _ => u b) w i := by
  unfold assemble join
  unfold visible at v
  split
  · rw [show i=0 by omega,a]
  split
  · rfl
  split
  · rw [show i-10-b=0 by omega,c]
  rfl
theorem centers (b d : Nat) (g u h w : H R) :
    assemble b g u h w 5=g 5 ∧ assemble b g u h w (15+b)=h 5 ∧
      assemble b g u h w (span b d)=w d := by
  unfold assemble join span
  refine ⟨rfl,?_,?_⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),show 15+b-10-b=5 by omega];rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        show 10+(b+(10+d))-10-b-10=d by omega]
theorem reading (b d : Nat) (x : Frame R) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) (g u h w : H R) (a : g 0=x) (c : h 0=u b) :
    observation b F f (assemble b g u h w) * hit (assemble b g u h w (span b d)==x)=
      F (g 5) (h 5)*outside x b d f u w := by
  obtain ⟨r,s,t⟩ := centers b d g u h w
  rw [observation,r,s,t,hf _ _ (visible_eq b g u h w x a c),outside,Int.mul_assoc]
end Boundary
end
section
-- Blocks
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary
namespace Blocks
variable {R : Type} [Field R] (l : List R) (V : List (Frame R))
noncomputable def endSum (x : Frame R) (b d : Nat) (f : H R → Int) (u : H R) (v : Frame R) :=
  walk V v d (outside x b d f u)
noncomputable def second (x : Frame R) (b d : Nat) (f : H R → Int)
    (F : Frame R → Frame R → Int) (z : Frame R) (u : H R) :=
  total V (fun v => total V (fun w => Ten.weight l (u b) v w*
    (F z w*endSum V x b d f u v)))
noncomputable def splitTrace (b d : Nat) (f : H R → Int) (F : Frame R → Frame R → Int) :=
  total V (fun x => total V (fun y => total V (fun z =>
    Ten.weight l x y z*walk V y b (second l V x b d f F z))))
variable (hV : reps V) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem tail (x : Frame R) (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) (g : H R) (a : g 0=x) (u : H R) :
    walk V (u b) (10+d) (fun h => observation b F f (join 10 g (join b u h)) *
      hit (join 10 g (join b u h) (span b d)==x))=second l V x b d f F (g 5) u := by
  rw [History.split,second]
  apply Ten.original l nd full odd V hV
  intro h c
  rw [endSum,←FoldWalk.scale]
  congr 1
  funext w
  exact reading b d x f hf F g u h w a c
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) :
    Unpin.trace V (span b d) (observation b F f)=splitTrace l V b d f F := by
  unfold Unpin.trace splitTrace
  apply congr_total
  intro x _
  rw [span,History.split]
  apply Ten.original l nd full odd V hV
  intro g a
  rw [History.split]
  congr 1
  funext u
  exact tail l V hV nd full odd x b d f hf F g a u
end Blocks
end
section
-- Bridges
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks
namespace Bridges
variable {R : Type} [Field R] (l : List R) (V : List (Frame R))
noncomputable def sum (F : Frame R → Frame R → Int) (x y u v : Frame R) :=
  total V (fun z => total V (fun w => (Ten.weight l x y z*Ten.weight l u v w)*F z w))
noncomputable def integrate (b d : Nat) (f : H R → Int)
    (G : Frame R → Frame R → Frame R → Frame R → Int) :=
  total V (fun x => total V (fun y => walk V y b (fun u =>
    total V (fun v => G x y (u b) v*endSum V x b d f u v))))
theorem first (x y : Frame R) (b d : Nat) (f : H R → Int)
    (F : Frame R → Frame R → Int) (u : H R) :
    total V (fun z => Ten.weight l x y z*second l V x b d f F z u) =
      total V (fun v => sum l V F x y (u b) v*endSum V x b d f u v) := by
  unfold second sum
  simp only [←Sieve.scale]
  rw [Sieve.swap]
  apply congr_total
  intro v _
  rw [Int.mul_comm _ (endSum V x b d f u v),←Sieve.scale]
  apply congr_total
  intro z _
  rw [←Sieve.scale]
  apply congr_total
  intro w _
  ac_rfl
theorem contracted (b d : Nat) (f : H R → Int) (F : Frame R → Frame R → Int) :
    splitTrace l V b d f F=integrate V b d f (sum l V F) := by
  unfold splitTrace integrate
  apply congr_total
  intro x _
  apply congr_total
  intro y _
  have e (g : H R → Int) (a : Int) : a*walk V y b g = walk V y b (fun u => a*g u) :=
    (FoldWalk.scale V y b a g).symm
  simp only [e]
  rw [←FoldWalk.exchange]
  congr 1
  funext u
  exact first l V x y b d f F u
variable (hV : reps V) (nd : l.Nodup) (full : ∀ t, t ∈ l) (odd : (2:R)≠0)
include hV nd full odd
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f)
    (F : Frame R → Frame R → Int) :
    Unpin.trace V (span b d) (observation b F f)=integrate V b d f (sum l V F) :=
  (Blocks.original l V hV nd full odd b d f hf F).trans (contracted l V b d f F)
theorem completions (x y u v : Frame R) :
    sum l V (fun _ _ => 1) x y u v=Kernel.pathsOf l 10 x y*Kernel.pathsOf l 10 u v := by
  unfold sum
  simp only [Int.mul_one,Sieve.scale,Ten.mass l nd full odd V hV u v]
  simp only [Int.mul_comm _ (Kernel.pathsOf l 10 u v),Sieve.scale,Ten.mass l nd full odd V hV x y]
end Bridges
end
section
-- Envelopes
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
namespace Envelopes
def band (a b c : Int) := 0≤a ∧ a≤b ∧ b≤c
theorem mul {a b c d e f : Int} (h : band a b c) (k : band d e f) :
    band (a*d) (b*e) (c*f) :=
  ⟨Int.mul_nonneg h.1 k.1, Int.mul_le_mul h.2.1 k.2.1 k.1 (Int.le_trans h.1 h.2.1),
    Int.mul_le_mul h.2.2 k.2.2 (Int.le_trans k.1 k.2.1) (Int.le_trans (Int.le_trans h.1 h.2.1) h.2.2)⟩
theorem add {a b c d e f : Int} (h : band a b c) (k : band d e f) :
    band (a+d) (b+e) (c+f) := by unfold band at *;omega
theorem sum {X : Type} (J : List X) (a b c : Int) (w f : X → Int)
    (h : ∀ z, band (a*w z) (b*f z) (c*w z)) :
    band (a*total J w) (b*total J f) (c*total J w) := by
  induction J with
  | nil => simp [total,band]
  | cons z J ih =>
    change band (a*(w z+total J w)) (b*(f z+total J f)) (c*(w z+total J w))
    simp only [Int.mul_add]
    exact add (h z) ih
def lo (p : Int) := (p-2)*p^4
def hi (p : Int) := (p+2)*p^4
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem five (x y : Frame R) : band (lo l.length) ((V.length:Int)*Kernel.pathsOf l 5 x y) (hi l.length) := by
  have g := Farey.mixing l nd full odd hp 0 x y
  dsimp only at g
  rw [←Regular.card V hV l nd full x odd hp] at g
  unfold band lo hi
  refine ⟨Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega)),?_⟩
  change _≤(V.length:Int)*Mixing.walks (nb l) edge y 4 x ∧ _
  unfold Kernel.pathsOf
  constructor <;> grind
theorem bridge (x y z : Frame R) :
    band (lo l.length^2) ((V.length:Int)^2*Ten.weight l x y z) (hi l.length^2) := by
  have e := mul (five l nd full odd hp V hV x z) (five l nd full odd hp V hV z y)
  unfold Ten.weight band
  unfold band at e
  grind
theorem all (x y u v : Frame R) (f : Frame R → Frame R → Int) (h : ∀ z w, 0≤f z w) :
    let r := total V (fun z => total V (f z))
    band (lo l.length^4*r) ((V.length:Int)^4*Bridges.sum l V f x y u v) (hi l.length^4*r) := by
  apply sum
  intro z
  apply sum
  intro w
  have e := mul (mul (bridge l nd full odd hp V hV x y z) (bridge l nd full odd hp V hV u v w))
    (show band (f z w) (f z w) (f z w) from ⟨h z w,Int.le_refl _,Int.le_refl _⟩)
  unfold band at e ⊢
  grind
end Envelopes
end
section
-- WindowBounds
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open Envelopes
namespace WindowBounds
theorem range (p : Int) (hp : 3≤p) :
    p*(hi p^4-lo p^4)≤1872*lo p^4 ∧ p*(hi p^2-lo p^2)≤72*lo p^2 := by
  have e : 0≤p-3 := by omega
  have e2 := Int.pow_nonneg (m:=2) e
  have e3 := Int.pow_nonneg (m:=3) e
  have e4 := Int.pow_nonneg (m:=4) e
  have a : p*((p+2)^4-(p-2)^4)≤1872*(p-2)^4 := by grind
  have b : p*((p+2)^2-(p-2)^2)≤72*(p-2)^2 := by grind
  have c := Int.mul_le_mul_of_nonneg_right a (Int.pow_nonneg (m:=16) (show 0≤p by omega))
  have d := Int.mul_le_mul_of_nonneg_right b (Int.pow_nonneg (m:=8) (show 0≤p by omega))
  unfold hi lo
  constructor <;> grind
theorem facts (p v : Int) (h : 3≤p) (e : 2*v=p^2-1) :
    1≤v ∧ p^2≤3*v ∧ p≤v := by
  have a := Int.mul_nonneg (show 0≤p-3 by omega) (show 0≤p by omega)
  grind
theorem cancel {k a b : Int} (hk : 0<k) (h : Sizes.near (k*a) (k*b)) : Sizes.near a b := by
  have t := h.1
  rw [←Int.mul_neg] at t
  exact ⟨Int.le_of_mul_le_mul_left t hk,Int.le_of_mul_le_mul_left h.2 hk⟩
theorem compare (p v a c d j : Int) (hp : 3≤p) (e : 2*v=p^2-1) (ha : 0≤a)
    (h : p*(c-a)≤1872*a) (db : band (a*(v*v)) d (c*(v*v)))
    (jb : band (a*(p*v)) j (c*(p*v))) : Sizes.near (p*(p*j-2*d)) (5617*d) := by
  have ⟨v1,v2,v3⟩ := facts p v hp e
  have ap := Int.mul_nonneg ha (show 0≤v by omega)
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (Int.pow_nonneg (m:=2) (show 0≤p by omega))
    (show 0≤v by omega))
  have h2 := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (show 0≤v by omega) (show 0≤v by omega))
  have s := Int.mul_le_mul_of_nonneg_right v2 ap
  have t := Int.mul_le_mul_of_nonneg_right v3 ap
  have u := Int.mul_le_mul_of_nonneg_left jb.2.1 (Int.pow_nonneg (m:=2) (show 0≤p by omega))
  have w := Int.mul_le_mul_of_nonneg_left jb.2.2 (Int.pow_nonneg (m:=2) (show 0≤p by omega))
  have r := Int.mul_le_mul_of_nonneg_left db.2.1 (show 0≤p by omega)
  have q := Int.mul_le_mul_of_nonneg_left db.2.2 (show 0≤p by omega)
  have m := Int.mul_nonneg (show 0≤p by omega) ap
  have n : p*p^2*a*v=2*p*a*v*v+p*a*v := by grind
  have pos := db.2.1
  have pos' := db.1
  unfold Sizes.near
  constructor <;> grind
end WindowBounds
end
section
-- Centers
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open Envelopes WindowBounds
namespace Centers
theorem one (p v a c d j : Int) (hp : 3≤p) (hv : 1≤v)
    (h : p*(c-a)≤72*a) (db : band (a*v) d (c*v)) (jb : band a j c) :
    Sizes.near (p*(v*j-d)) (72*d) := by
  have h1 := Int.mul_le_mul_of_nonneg_right h (show 0≤v by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left jb.2.1
    (Int.mul_nonneg (show 0≤p by omega) (show 0≤v by omega))
  have h3 := Int.mul_le_mul_of_nonneg_left jb.2.2
    (Int.mul_nonneg (show 0≤p by omega) (show 0≤v by omega))
  have u := Int.mul_le_mul_of_nonneg_left db.2.1 (show 0≤p by omega)
  have w := Int.mul_le_mul_of_nonneg_left db.2.2 (show 0≤p by omega)
  have z := db.2.1
  unfold Sizes.near
  constructor <;> grind
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem single (x y z : Frame R) :
    let p : Int := l.length
    let v : Int := V.length
    let d := Kernel.pathsOf l 10 x y
    0<d ∧ Sizes.near (p*(v*Ten.weight l x y z-d)) (72*d) := by
  have e := Regular.card V hV l nd full x odd hp
  have v := (facts _ _ hp e).1
  have a := Envelopes.bridge l nd full odd hp V hV x y
  have b := Envelopes.sum V (lo l.length^2) ((V.length:Int)^2) (hi l.length^2)
    (fun _ => 1) (Ten.weight l x y) (fun w => by simpa using a w)
  rw [Distance.const,Int.one_mul,Ten.mass l nd full odd V hV] at b
  have u := one _ _ _ _ _ _ hp v (WindowBounds.range _ hp).2 b (a z)
  have pos := Int.pow_pos (m:=2) (show 0<(V.length:Int) by omega)
  dsimp only
  constructor
  · have q : 0<lo l.length := Int.mul_pos (show 0<(l.length:Int)-2 by omega) (Int.pow_pos (by omega))
    have j := Int.mul_pos (Int.pow_pos (m:=2) q) (show 0<(V.length:Int) by omega)
    exact Int.lt_of_mul_lt_mul_left
      (by rw [Int.mul_zero];exact Int.lt_of_lt_of_le j b.2.1) (Int.le_of_lt pos)
  · apply cancel pos
    unfold Sizes.near at u ⊢
    constructor <;> grind
theorem pair (x y u v : Frame R) :
    let p : Int := l.length
    let d := Bridges.sum l V (fun _ _ => 1) x y u v
    let j := Bridges.sum l V A x y u v
    Sizes.near (p*(p*j-2*d)) (5617*d) := by
  have a := Regular.card V hV l nd full x odd hp
  have pos := (facts _ _ hp a).1
  have d := Envelopes.all l nd full odd hp V hV x y u v (fun _ _ => 1) (by intros;decide)
  have j := Envelopes.all l nd full odd hp V hV x y u v A GapFactors.pos
  dsimp only at d j ⊢
  simp only [Distance.const,Int.one_mul] at d
  simp only [degree V hV l nd full,Distance.const] at j
  have b := WindowBounds.compare _ _ _ _ _ _ hp a (Int.pow_nonneg (by
    exact Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega)))) (WindowBounds.range _ hp).1 d j
  apply cancel (Int.pow_pos (m:=4) (show 0<(V.length:Int) by omega))
  unfold Sizes.near at b ⊢
  constructor <;> grind
end Centers
end
section
-- IntegrateFar
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks Bridges
namespace IntegrateFar
variable {R : Type} [Field R] (V : List (Frame R))
theorem end_pos (x : Frame R) (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g)
    (u : H R) (v : Frame R) : 0≤endSum V x b d f u v := by
  have a := FoldWalk.mono V v d (fun _ => 0) (outside x b d f u)
    (fun w => Int.mul_nonneg (h _) (by unfold hit;split <;> decide))
  have e : walk V v d (fun _ => 0)=0 := by
    simpa using FoldWalk.scale V v d 0 (fun _ => 0)
  rw [e] at a
  exact a
theorem mono (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g)
    (F G : Frame R → Frame R → Frame R → Frame R → Int)
    (t : ∀ x y u v, F x y u v≤G x y u v) :
    integrate V b d f F≤integrate V b d f G := by
  apply Incident.compare
  intro x
  apply Incident.compare
  intro y
  apply FoldWalk.mono
  intro u
  apply Incident.compare
  intro v
  exact Int.mul_le_mul_of_nonneg_right (t _ _ _ _) (end_pos V _ _ _ _ h _ _)
theorem linear (b d : Nat) (f : H R → Int) (p q : Int)
    (F G : Frame R → Frame R → Frame R → Frame R → Int) :
    integrate V b d f (fun x y u v => p*F x y u v-q*G x y u v)=
      p*integrate V b d f F-q*integrate V b d f G := by
  unfold integrate
  rw [←Sieve.distribute]
  apply congr_total
  intro x _
  rw [←Sieve.distribute]
  apply congr_total
  intro y _
  rw [←FoldWalk.linear]
  congr 1
  funext u
  rw [←Sieve.distribute]
  apply congr_total
  intro v _
  grind
theorem compare (b d : Nat) (f : H R → Int) (h : ∀ g, 0≤f g) (p : Int)
    (F G : Frame R → Frame R → Frame R → Frame R → Int)
    (t : ∀ x y u v, Sizes.near (p*(p*F x y u v-2*G x y u v)) (5617*G x y u v)) :
    Sizes.near (p*(p*integrate V b d f F-2*integrate V b d f G)) (5617*integrate V b d f G) := by
  have a := mono V b d f h (fun x y u v => 0*F x y u v-5617*G x y u v)
    (fun x y u v => p^2*F x y u v-(2*p)*G x y u v)
    (fun x y u v => by have := (t x y u v).1;grind)
  have z := mono V b d f h (fun x y u v => p^2*F x y u v-(2*p)*G x y u v)
    (fun x y u v => 0*F x y u v-(-5617)*G x y u v)
    (fun x y u v => by have := (t x y u v).2;grind)
  rw [linear,linear] at a z
  unfold Sizes.near
  constructor <;> grind
end IntegrateFar
end
section
-- Far
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks Bridges OffsetView
namespace Far
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int))
include nd full odd hp
theorem trace (V : List (Frame R)) (hV : reps V) (b d : Nat) (f : H R → Int)
    (hf : Expose.fixed b f) (pos : ∀ g, 0≤f g) :
    let p : Int := l.length
    let main := Unpin.trace V (span b d) (fun g => FrameLaw.center b g*f g)
    let all := Unpin.trace V (span b d) f
    Sizes.near (p*(p*main-2*all)) (5617*all) := by
  have a := IntegrateFar.compare V b d f pos _ _ _ (Centers.pair l nd full odd hp V hV)
  rw [←Bridges.original l V hV nd full odd b d f hf A,
      ←Bridges.original l V hV nd full odd b d f hf (fun _ _ => 1)] at a
  have e : observation b (fun _ _ => 1) f=f := by funext g;simp [observation]
  rw [e] at a
  exact a
theorem average (x : Frame R) (n : Nat) (t : Slot) (v : good n t) (J : List Slot) (h : off n t J) :
    let p : Int := l.length
    let M := number l n (Exclude.both x t J)
    let N := number l n (Exclude.noneOf x J)
    Sizes.near (p*(p*M-2*N)) (5617*N) := by
  obtain ⟨V,hV⟩ := Vertices.exists_reps l full x
  have ⟨i,j,u,r⟩ := FrameLaw.original l nd full V hV x n t v J h
  have a := trace l nd full odd hp V hV (t.2.2-10) (n-t.2.2-10) _ i j
  have g := v.2
  simp [long] at g
  dsimp only at a ⊢
  rw [show span (t.2.2-10) (n-t.2.2-10)=n by unfold span;omega,←u,←r] at a
  have z := (WindowBounds.facts _ _ hp (Regular.card V hV l nd full x odd hp)).1
  apply WindowBounds.cancel (Int.mul_pos (show 0<(V.length:Int) by omega) (show 0<(l.length:Int) by omega))
  unfold Sizes.near at a ⊢
  constructor <;> grind
theorem marginal (x : Frame R) (n : Nat) (t : Slot) (v : good n t) :
    let p : Int := l.length
    Sizes.near (p*(p*number l n (sees x t)-2*count l n)) (120*count l n) := by
  have ⟨z,i,j,e,_⟩ := data n t v
  simp only [left,right] at i j e
  have k := Single.chord_rate l nd full odd hp x t.2.1 t.2.2 (n-t.2.2)
    (by omega) (by omega) (by omega)
  dsimp only at k
  rw [show t.2.2+(n-t.2.2)=n by omega] at k
  have q := k.2.2 (by omega)
  rw [show Errors.coeff t.2.2 (n-t.2.2)=2 by unfold Errors.coeff;split <;> omega] at q
  have r : number l n (sees x t)=number l n (E x t.2.1 t.2.2) := by
    apply SlotRate.congruent
    intro w len sw
    change event x t.1 _ _ w=Gluing.check x false t.2.2 t.2.1 w
    rw [Orbit.read _ _ _ _ _ sw (by omega)]
    simp [event,z,show t.2.2≠3 by omega,show t.2.1+w.length≠t.2.1+t.2.2+3 by omega]
  rw [r]
  exact q
end Far
end
section
-- Distant
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open OffsetView Exclude
namespace Distant
theorem subtract (p T M N j : Int) (h : 0≤N ∧ N≤T)
    (a : Sizes.near (p*(p*j-2*N)) (5617*N)) (b : Sizes.near (p*(p*M-2*T)) (120*T)) :
    Sizes.near (p^2*(T*j-M*N)) (5737*T^2) := by
  have t := Int.le_trans h.1 h.2
  have w := Int.mul_le_mul_of_nonneg_right h.2 t
  have u := Int.mul_le_mul_of_nonneg_left a.1 t
  have v := Int.mul_le_mul_of_nonneg_left a.2 t
  have r := Int.mul_le_mul_of_nonneg_left b.1 h.1
  have s := Int.mul_le_mul_of_nonneg_left b.2 h.1
  unfold Sizes.near
  constructor <;> grind
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (x : Frame R) (n : Nat)
include nd full odd hp
theorem original : Expense.distant l n x 5737 := by
  intro t J h k g
  have v : good n t := ⟨h,k⟩
  have p : off n t J := fun u m => ⟨⟨(g u m).1,(g u m).2.1⟩,(g u m).2.2⟩
  exact subtract _ _ _ _ _ (Exclude.sizes l n nd full _) (Far.average l nd full odd hp x n t v J p)
    (Far.marginal l nd full odd hp x n t v)
theorem product (hn : 7≤n) (S : List D) (f : family n S) :
    let J := Charges.schedule n S
    let T := count l n
    Sizes.near ((l.length:Int)^2*(T*Telescope.product l n x J-T^J.length*number l n (avoid S)))
      (722955*(m n S:Int)*(S.length:Int)*T^(J.length+1)) :=
  Telescope.of_distant l n x nd full odd hp hn S f 5737 (by decide) (original l nd full odd hp x n)
end Distant
end
section
-- WindowLaw
open Lean.Grind Cuts Farey Sieve Totals Splice Around Segment Transport Sample Orbit Entries
open scoped Classical
open Span Reading Windows
open Vertices Regular
open History Boundary Blocks
namespace WindowLaw
variable {R : Type} [Field R] (l : List R) (nd : l.Nodup) (full : ∀ t, t ∈ l)
    (odd : (2:R)≠0) (hp : 3≤(l.length:Int)) (V : List (Frame R)) (hV : reps V)
include nd full odd hp hV
theorem fraction (x y u w : Frame R) :
    let p : Int := l.length
    let v : Int := V.length
    let d := Bridges.sum l V (fun _ _ => 1) x y u w
    let j := Bridges.sum l V A x y u w
    0<d ∧ Sizes.near (p^2*(v*j-p*d)) (5618*v*d) := by
  have z := Regular.card V hV l nd full x odd hp
  have pos : 0<Bridges.sum l V (fun _ _ => 1) x y u w := by
    rw [Bridges.completions l V hV nd full odd]
    exact Int.mul_pos (Centers.single l nd full odd hp V hV x y x).1
      (Centers.single l nd full odd hp V hV u w u).1
  have a := WindowBounds.facts _ _ hp z
  have q := Centers.pair l nd full odd hp V hV x y u w
  dsimp only at q ⊢
  have r := Int.mul_le_mul_of_nonneg_left q.1 (show 0≤(V.length:Int) by omega)
  have t := Int.mul_le_mul_of_nonneg_left q.2 (show 0≤(V.length:Int) by omega)
  have e := Int.mul_le_mul_of_nonneg_right a.2.2 (Int.le_of_lt pos)
  have h := Int.mul_nonneg (show 0≤(l.length:Int) by omega) (Int.le_of_lt pos)
  have key : (l.length:Int)^2=2*(V.length:Int)+1 := by omega
  have aux := congrArg (fun a : Int => a*(l.length:Int)*Bridges.sum l V (fun _ _ => 1) x y u w) key
  refine ⟨pos,?_⟩
  unfold Sizes.near
  constructor <;> grind
theorem original (b d : Nat) (f : H R → Int) (hf : Expose.fixed b f) :
    (∀ F : Frame R → Frame R → Int,
      Unpin.trace V (span b d) (observation b F f) =
        Bridges.integrate V b d f (Bridges.sum l V F)) ∧
    (∀ x y u w : Frame R,
      Bridges.sum l V (fun _ _ => 1) x y u w=Kernel.pathsOf l 10 x y*Kernel.pathsOf l 10 u w) ∧
    (∀ x y z : Frame R, 0<Kernel.pathsOf l 10 x y ∧ Sizes.near
      ((l.length:Int)*((V.length:Int)*Ten.weight l x y z-Kernel.pathsOf l 10 x y))
      (72*Kernel.pathsOf l 10 x y)) ∧
    (∀ x y u w : Frame R,
      let D := Bridges.sum l V (fun _ _ => 1) x y u w
      let M := Bridges.sum l V A x y u w
      0<D ∧ Sizes.near ((l.length:Int)^2*((V.length:Int)*M-(l.length:Int)*D))
        (5618*(V.length:Int)*D)) :=
  ⟨Bridges.original l V hV nd full odd b d f hf,Bridges.completions l V hV nd full odd,
    Centers.single l nd full odd hp V hV,fraction l nd full odd hp V hV⟩
end WindowLaw
end
section
-- BitMass
open Cuts Sieve Strata
open scoped Classical
namespace BitMass
abbrev W := List (Fin 2)
noncomputable def b (n : Nat) : Int := (solutions 2 n).length
theorem value (n : Nat) (hn : 1≤n) : 6*b n=2^n+2*(-1)^n :=
  Binary.binary_count n hn
theorem all_words (n : Nat) : words 2 n = Totals.alphabet [0,1] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,ih,Totals.alphabet]
    simp only [cart,show List.finRange 2 = [0,1] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_map,Function.comp_def]
    rfl
theorem expand (n : Nat) (f : W → Int) :
    total (words 2 (n+1)) f =
      total (words 2 n) (fun w => f (0::w)) + total (words 2 n) (fun w => f (1::w)) := by
  rw [all_words,Totals.expand,all_words]
  simp [total]
theorem split_sum (i j : Nat) (f : W → Int) :
    total (words 2 (i+j)) f =
    total (words 2 i) (fun a => total (words 2 j) (fun c => f (a++c))) := by
  induction i generalizing f with
  | zero => simp [words,total]
  | succ i ih =>
    rw [Nat.succ_add,expand,expand i,ih,ih]
    rfl
theorem filter_mass {X : Type} (J : List X) (h : X → Bool) (f : X → Int) :
    total (J.filter h) f = total J (fun x => f x*hit (h x)) := by
  induction J with
  | nil => rfl
  | cons x xs ih =>
    cases e : h x <;> simp [total,hit,e] at ih ⊢ <;> rw [ih]
theorem mass (n : Nat) (f : W → Int) :
    total (solutions 2 n) f =
    total (words 2 n) (fun w => f w*hit (decide (solution w))) :=
  filter_mass _ _ _
def rot (w : W) (i : Nat) := w.drop i ++ w.take i
theorem rotate (n i : Nat) (hi : i≤n) (f : W → Int) :
    total (solutions 2 n) (fun w => f (rot w i))=total (solutions 2 n) f := by
  have e : n=i+(n-i) := by omega
  rw [mass,mass,e,split_sum,swap,show i+(n-i)=n-i+i by omega,split_sum]
  apply Labelled.eq_total
  intro v _
  apply Labelled.eq_total
  intro a ha
  have len := (words_mem 2 i a).mp ha
  have r : solution (a++v) ↔ solution (v++a) := ⟨Arcs.rotate a v,Arcs.rotate v a⟩
  rw [rot,←len,List.drop_left,List.take_left]
  simp only [hit,decide_eq_true_eq,r]
theorem sum_add {X : Type} (l : List X) (f g : X → Int) :
    total l (fun x => f x+g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
end BitMass
end
section
-- BitStates
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
namespace BitStates
local instance : DecidableEq B := fun x y => by
  cases x; cases y
  exact decidable_of_iff _ (Mat.mk.injEq ..).to_iff.symm
def states : List B := [I,J,Binary.K,L,Q,Binary.W]
theorem complete (w : W) : M w ∈ states := by
  induction w with
  | nil => exact List.Mem.head _
  | cons x w ih =>
    rw [M]
    exact (show ∀ P ∈ states, ∀ t : Fin 2, mul P (step t) ∈ states by decide +kernel) _ ih x
theorem sol (w : W) : solution w ↔ M w=I := by
  constructor
  · rintro ⟨x,h,e⟩
    have g : x=1 := by unfold sign at h; rw [show (-1:Fin 2)=1 by decide] at h; exact h.elim id id
    rw [e,g]; rfl
  · exact fun h => ⟨1,.inl rfl,h⟩
theorem classify (w : W) : (M w).c=0 ↔ M w=I ∨ M w=Q := by
  exact (show ∀ P ∈ states, P.c=0 ↔ P=I ∨ P=Q by decide +kernel) _ (complete w)
theorem inverse (u v : W) (h : solution (u++v)) : (M u).c=(M v).c := by
  rw [sol,concat] at h
  exact (show ∀ P ∈ states, ∀ T ∈ states, mul T P=I → P.c=T.c by decide +kernel)
    _ (complete u) _ (complete v) h
noncomputable def tag (P : B) (w : W) := hit (decide (M w=P))
theorem card (n : Nat) (P : B) (h : P=I ∨ P=Q) : total (words 2 n) (tag P)=paths n P := by
  have e (w : W) : mul (M w) P=I ↔ M w=P := by
    rcases h with rfl | rfl
    · exact (show ∀ T ∈ states, mul T I=I ↔ T=I by decide +kernel) _ (complete w)
    · exact (show ∀ T ∈ states, mul T Q=I ↔ T=Q by decide +kernel) _ (complete w)
  rw [paths,Labelled.mass]
  unfold tag
  simp only [hit,decide_eq_true_eq,e]
theorem equal_counts (n : Nat) (hn : 1≤n) :
    paths n I=b n ∧ paths n Q=b n ∧ paths n L=b n := by
  have e : paths n I=b n := by
    rw [←card n I (.inl rfl),b,solutions,Labelled.mass]
    unfold tag
    simp only [hit,decide_eq_true_eq,sol]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  refine ⟨e,?_,(Binary.invariant k).1.symm.trans e⟩
  rw [←e]
  clear e hn
  induction k with
  | zero =>
    have h := Binary.transitions 0
    have z : paths 0 I = 1 ∧ paths 0 J = 0 ∧ paths 0 Binary.K = 0 ∧
        paths 0 L = 0 ∧ paths 0 Q = 0 ∧ paths 0 Binary.W = 0 := by
      simp only [Binary.initial,I,J,Binary.K,L,Q,Binary.W,mul,step,scalar,Mat.mk.injEq]
      decide +kernel
    omega
  | succ k ih =>
    have h := Binary.transitions (k+1)
    have a := Binary.invariant k
    omega
end BitStates
end
section
-- BitGaps
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
namespace BitGaps
def equal (d : Nat) (w : W) := decide ((M (w.take d)).c=0)
theorem split (u : W) (n : Nat) :
    total (words 2 n) (fun v => hit (decide ((M u).c=0))*hit (decide (solution (u++v)))) =
      tag I u*paths n I + tag Q u*paths n Q := by
  simp only [scale]
  rw [paths,Labelled.mass]
  by_cases h : (M u).c=0
  · rcases (classify u).mp h with e|e
    · have z : I≠Q := by intro a; have t := congrArg Mat.b a; exact (by decide : I.b≠Q.b) t
      simp only [tag,hit,decide_eq_true_eq,sol,concat,show I.c=0 from rfl,e,z,ite_true,ite_false,
        Int.zero_mul,Int.one_mul,Int.add_zero]
    · have z : Q≠I := by intro a; have t := congrArg Mat.b a; exact (by decide : Q.b≠I.b) t
      rw [paths,Labelled.mass]
      simp only [tag,hit,decide_eq_true_eq,sol,concat,show Q.c=0 from rfl,e,z,ite_true,ite_false,
        Int.zero_mul,Int.one_mul,Int.zero_add]
  · have a : M u≠I := fun e => h ((classify u).mpr (.inl e))
    have c : M u≠Q := fun e => h ((classify u).mpr (.inr e))
    simp [hit,h,tag,a,c,total]
theorem start (d e : Nat) (hd : 1≤d) (he : 1≤e) :
    total (solutions 2 (d+e)) (fun w => hit (equal d w))=2*b d*b e := by
  rw [mass,split_sum]
  have a := equal_counts d hd
  have c := equal_counts e he
  refine Eq.trans (b:=total (words 2 d) (fun u => paths e I*tag I u+paths e Q*tag Q u)) ?_ ?_
  · apply Labelled.eq_total
    intro u m
    have l := (words_mem 2 d u).mp m
    rw [Int.mul_comm,Int.mul_comm (paths e Q),←split]
    unfold equal
    rw [←l]
    simp only [List.take_left]
  · rw [sum_add,scale,scale,card _ _ (.inl rfl),card _ _ (.inr rfl),a.1,a.2.1,c.1,c.2.1]
    grind
theorem original (d e i : Nat) (hd : 1≤d) (he : 1≤e) (hi : i<d+e) :
    total (solutions 2 (d+e)) (fun w => hit (equal d (rot w (i+1))))=2*b d*b e := by
  rw [rotate _ _ hi (fun w => hit (equal d w)),start d e hd he]
end BitGaps
end
section
-- BitMove
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
open BitGaps
namespace BitMove
theorem length (w : W) (i : Nat) : (rot w i).length=w.length := by
  simp only [rot,List.length_append,List.length_drop,List.length_take]
  omega
theorem add (w : W) (i j : Nat) (h : i+j≤w.length) :
    rot (rot w i) j = rot w (i+j) := by
  have a : j≤(w.drop i).length := by simp only [List.length_drop];omega
  rw [rot,rot,rot,List.take_append_of_le_length a,List.drop_append_of_le_length a,
    List.drop_drop,List.append_assoc,←List.take_add]
theorem end_turn (w : W) : rot w w.length=w := by simp [rot]
theorem preserve (w : W) (i : Nat) (s : solution w) : solution (rot w i) :=
  Arcs.rotate (w.take i) (w.drop i) (by rwa [List.take_append_drop])
theorem reverse (w : W) (i j : Nat) (hi : i<j) (hj : j<w.length) (s : solution w) :
    equal (j-i) (rot w (i+1)) = equal (w.length-(j-i)) (rot w (j+1)) := by
  let u := rot w (i+1)
  let d := j-i
  have a : rot u d=rot w (j+1) := by
    dsimp [u,d]
    rw [add w _ _ (by omega),show i+1+(j-i)=j+1 by omega]
  have c : (u.drop d).length=w.length-d := by rw [List.length_drop,length]
  have e : solution (u.take d ++ u.drop d) := by rw [List.take_append_drop];exact preserve w _ s
  have t : (rot u d).take (w.length-d)=u.drop d := by
    rw [←c,rot,List.take_left]
  rw [←a]
  change decide ((M (u.take d)).c=0) = decide ((M ((rot u d).take (w.length-d))).c=0)
  rw [t,BitStates.inverse _ _ e]
theorem prefix_c (w : W) (d : Nat) (h : d<w.length) :
    (M (w.take (d+1))).c=Cuts.K (w.take d) := by
  rw [List.take_add_one,List.getElem?_eq_getElem h]
  change (M (w.take d ++ [w[d]])).c=_
  rw [concat]
  simp only [M,mul,step,scalar,Cuts.K]
  grind
theorem straight (w : W) (i j : Nat) (hi : i<j) (hj : j<w.length) :
    Arcs.flag w (i,j) = !equal (j-i) (rot w (i+1)) := by
  have a : j-i ≤ (w.drop (i+1)).length := by rw [List.length_drop];omega
  have e : j-i-1 < (w.drop (i+1)).length := by omega
  apply Bool.eq_iff_iff.mpr
  rw [Arcs.flag,decide_eq_true_eq]
  simp only [Arcs.middle,equal,rot,List.take_append_of_le_length a]
  rw [show j-i=j-i-1+1 by omega,prefix_c _ _ e,Nat.add_sub_cancel]
  have g (x : Fin 2) : sign x ↔ x≠0 := by
    unfold sign
    rw [show (-1:Fin 2)=1 by decide]
    omega
  simp [g]
theorem span (w : W) (n i : Nat) (h : w∈solutions 2 n) (hn : 7≤n) (hi : i<n) :
    Arcs.flag w (if i+3<n then (i,i+3) else (i+3-n,i)) = !equal 3 (rot w (i+1)) := by
  obtain ⟨l,s⟩ := (sol_mem 2 n w).mp h
  split
  · rw [straight w _ _ (by omega) (by omega),Nat.add_sub_cancel_left]
  · rw [straight w _ _ (by omega) (by omega),reverse w _ _ (by omega) (by omega) s,
      show w.length-(i-(i+3-n))=3 by omega]
theorem diagonal (n i j : Nat) (hi : i<j) (hj : j<n) :
    total (solutions 2 n) (fun w => hit (!Arcs.flag w (i,j)))=2*b (j-i)*b (n-(j-i)) := by
  have e := BitGaps.original (j-i) (n-(j-i)) i (by omega) (by omega) (by omega)
  rw [show j-i+(n-(j-i))=n by omega] at e
  refine Eq.trans ?_ e
  apply Labelled.eq_total
  intro w m
  have l := ((sol_mem 2 n w).mp m).1
  rw [straight w i j hi (by omega),Bool.not_not]
end BitMove
end
section
-- BitRuns
open Cuts Sieve Strata BitMass
open Binary (B I J L Q paths)
open scoped Classical
open BitStates
open BitGaps
open BitMove
namespace BitRuns
def key (entry : Bool) : W := if entry then [1,1,0] else [0,1,1]
def event (entry a c : Bool) := if entry then !a && c else a && !c
def turn (entry : Bool) (w : W) := event entry (!equal 3 w) (!equal 3 (rot w 1))
def dia (n i : Nat) := if i+3<n then (i,i+3) else (i+3-n,i)
def after (n i : Nat) := if i+1<n then i+1 else 0
theorem local_pattern (entry : Bool) (u v : W) (hu : u.length=3) (hv : 1≤v.length) :
    turn entry (u++v) = (u == key entry) := by
  obtain ⟨a,u,rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0<u.length by omega)
  simp only [List.length_cons] at hu
  obtain ⟨c,u,rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0<u.length by omega)
  simp only [List.length_cons] at hu
  obtain ⟨d,u,rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0<u.length by omega)
  simp only [List.length_cons] at hu
  obtain rfl := List.length_eq_zero_iff.mp (show u.length=0 by omega)
  obtain ⟨z,v,rfl⟩ := List.length_pos_iff_exists_cons.mp hv
  change event entry (!equal 3 [a,c,d]) (!equal 3 [c,d,z]) = ([a,c,d] == key entry)
  exact (show ∀ e : Bool, ∀ i j k l : Fin 2,
    event e (!equal 3 [i,j,k]) (!equal 3 [j,k,l]) = ([i,j,k] == key e) by decide +kernel)
      entry a c d z
theorem fixed (n : Nat) (entry : Bool) (hn : 1≤n) :
    total (solutions 2 (3+n)) (fun w => hit (turn entry w))=b n := by
  have a : (words 2 3).filter (fun u => u == key entry)=[key entry] := by
    cases entry <;> decide +kernel
  let g := fun u : W => total (words 2 n) (fun v => hit (decide (solution (u++v))))
  have h : total (solutions 2 (3+n)) (fun w => hit (turn entry w)) =
      total ((words 2 3).filter (fun u => u == key entry)) g := by
    rw [mass,split_sum,filter_mass]
    apply Labelled.eq_total
    intro u hu
    rw [Int.mul_comm]
    dsimp only [g]
    rw [←scale]
    apply Labelled.eq_total
    intro v hv
    have lv := (words_mem 2 n v).mp hv
    rw [local_pattern entry u v ((words_mem 2 3 u).mp hu) (by omega)]
  rw [h,a]
  have c : total [key entry] g=paths n (M (key entry)) := by
    rw [paths,Labelled.mass]
    change g (key entry)+0=_
    simp only [g,Int.add_zero,hit,decide_eq_true_eq,sol,concat]
  rw [c]
  have e := equal_counts n hn
  cases entry
  · exact e.2.2
  · exact e.2.1
theorem reading (n i : Nat) (hi : i<n) (w : W) (hw : w.length=n) :
    rot (rot w (i+1)) 1=rot w (after n i+1) := by
  unfold after
  split
  · rw [BitMove.add _ _ _ (by omega)]
  · rw [show i+1=w.length by omega,end_turn]
theorem original (n i : Nat) (hn : 7≤n) (hi : i<n) (entry : Bool) :
    total (solutions 2 n) (fun w => hit (event entry (Arcs.flag w (dia n i))
      (Arcs.flag w (dia n (after n i)))))=b (n-3) := by
  have h := fixed (n-3) entry (by omega)
  rw [show 3+(n-3)=n by omega,←rotate n (i+1) hi] at h
  refine Eq.trans ?_ h
  apply Labelled.eq_total
  intro w m
  have le := ((sol_mem 2 n w).mp m).1
  have ha : after n i<n := by unfold after;split <;> omega
  rw [turn,reading _ _ hi _ le,dia,dia,span _ _ _ m hn hi,span _ _ _ m hn ha]
end BitRuns
end
section
-- BitPairs
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
namespace BitPairs
abbrev D := Nat × Nat
def gapsOf (n : Nat) := List.range' 2 (n-3)
def orientedPairs (n : Nat) := cart [true,false] (testList n)
def orientedGaps (n : Nat) := cart (gapsOf n) (List.range n)
def index (n : Nat) (z : Bool × D) : D :=
  if z.1 then (z.2.2-z.2.1,z.2.1) else (n-(z.2.2-z.2.1),z.2.2)
def recover (n : Nat) (z : D) :=
  if z.2+z.1<n then (true,z.2,z.2+z.1) else (false,z.2+z.1-n,z.2)
theorem distances (n d : Nat) : d∈gapsOf n ↔ 2≤d ∧ d+2≤n := by
  simp only [gapsOf,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,h,e⟩;omega
  · intro h;exact ⟨d-2,by omega,by omega⟩
theorem forward (n : Nat) (z : Bool × D) (h : z∈orientedPairs n) :
    index n z ∈ orientedGaps n ∧ recover n (index n z)=z := by
  obtain ⟨s,i,j⟩ := z
  simp only [orientedPairs,cart_mem,exact_tests,Frieze.diagonal] at h
  cases s <;> simp [index,recover,orientedGaps,cart_mem,distances] <;>
    (split <;> simp <;> omega)
theorem back (n d i : Nat) (h : (d,i)∈orientedGaps n) :
    recover n (d,i) ∈ orientedPairs n ∧ index n (recover n (d,i))=(d,i) := by
  simp only [orientedGaps,cart_mem,distances,List.mem_range] at h
  unfold recover
  split <;> simp [orientedPairs,cart_mem,exact_tests,Frieze.diagonal,index] <;> omega
theorem perm (n : Nat) :
    ((orientedPairs n).map (index n)).Perm (orientedGaps n) := by
  have nd := cart_nd [true,false] _ (by decide) (no_repetition n)
  have inj (a : Bool × D) (ha : a ∈ orientedPairs n) (c : Bool × D) (hc : c ∈ orientedPairs n)
      (e : index n a=index n c) : a=c :=
    (forward n a ha).2.symm.trans ((congrArg (recover n) e).trans (forward n c hc).2)
  apply (List.perm_ext_iff_of_nodup (nodup_map _ _ nd inj)
    (cart_nd _ _ (List.nodup_range') List.nodup_range)).mpr
  rintro ⟨d,i⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨z,h,e⟩
    exact e ▸ (forward n z h).1
  · intro h
    exact ⟨_,back n d i h⟩
theorem size (n : Nat) : 2*(testList n).length=n*(n-3) := by
  have e := (perm n).length_eq
  simp only [List.length_map,orientedPairs,orientedGaps,gapsOf,cart_size,
    List.length_cons,List.length_nil,List.length_range,List.length_range'] at e
  rw [Nat.mul_comm n]
  exact e
theorem perm_total {X : Type} {l m : List X} (p : l.Perm m) (f : X → Int) :
    total l f=total m f := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total,List.map_cons,List.sum_cons] at *;rw [ih]
  | swap x y t => simp only [total,List.map_cons,List.sum_cons];omega
  | trans _ _ ih ij => exact ih.trans ij
theorem rect {X Y : Type} (l : List X) (m : List Y) (f : X × Y → Int) :
    total (cart l m) f = total l (fun x => total m (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [cart,total,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.map_map,Function.comp_def] at *
    rw [ih]
theorem constant {X : Type} (l : List X) (c : Int) :
    total l (fun _ => c) = (l.length:Int)*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]
end BitPairs
end
section
-- BitAverage
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
open BitPairs
namespace BitAverage
noncomputable def convolution (n : Nat) := total (gapsOf n) (fun d => b d*b (n-d))
noncomputable def missing (n : Nat) (w : W) :=
  ((testList n).filter (fun z => !Arcs.flag w z)).length
theorem weighted (n : Nat) (f : Nat → Int) :
    total (testList n) (fun z => f (z.2-z.1) + f (n-(z.2-z.1))) =
      (n:Int)*total (gapsOf n) f := by
  have a := perm_total (perm n) (fun z => f z.1)
  have e : total ((orientedPairs n).map (index n)) (fun z => f z.1) =
      total (orientedPairs n) (fun z => f (index n z).1) := by
    simp only [total,List.map_map,Function.comp_def]
  rw [e,orientedPairs,rect,orientedGaps,rect] at a
  simp only [constant,List.length_range,scale] at a
  rw [sum_add,←a]
  change _ = (_ : Int) + ((_ : Int)+0)
  rw [Int.add_zero]
  rfl
theorem average (n : Nat) :
    total (solutions 2 n) (fun w => (missing n w:Int)) = (n:Int)*convolution n := by
  unfold missing
  simp only [Labelled.mass]
  rw [swap,convolution,←weighted n (fun d => b d*b (n-d))]
  apply Labelled.eq_total
  rintro ⟨i,j⟩ m
  obtain ⟨a,c,_⟩ := (exact_tests n i j).mp m
  rw [BitMove.diagonal n i j (by omega) c]
  dsimp only
  rw [show n-(n-(j-i))=j-i by omega]
  grind
theorem skips (n : Nat) (w : W) :
    ((testList n).filter (Arcs.flag w)).length + missing n w = (testList n).length := by
  unfold missing
  generalize testList n = J
  induction J with
  | nil => rfl
  | cons x xs ih =>
    cases h : Arcs.flag w x <;> simp [h] <;> omega
end BitAverage
end
section
-- BitCost
open Cuts Sieve Strata BitMass Diagonals
open scoped Classical
open BitPairs
open BitAverage BitRuns
namespace BitCost
noncomputable def chosen (n : Nat) (w : W) := (testList n).filter (Arcs.flag w)
def prev (n i : Nat) := if i=0 then n-1 else i-1
def pick (n : Nat) (S : List D) (i : Nat) := S.contains (dia n i)
def entering (n : Nat) (S : List D) (i : Nat) := pick n S i && !pick n S (prev n i)
def r (n : Nat) (S : List D) := ((List.range n).filter (entering n S)).length
noncomputable def cost (n : Nat) (w : W) := 2*(chosen n w).length+r n (chosen n w)
theorem read (n i : Nat) (hn : 7≤n) (hi : i<n) (w : W) :
    pick n (chosen n w) i=Arcs.flag w (dia n i) := by
  have m : dia n i∈testList n := by
    unfold dia
    split <;> rw [exact_tests] <;> unfold Frieze.diagonal <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [pick,chosen,List.contains_iff_mem,List.mem_filter,and_iff_right m]
theorem entry (n i : Nat) (hn : 7≤n) (hi : i<n) :
    total (solutions 2 n) (fun w => hit (entering n (chosen n w) i)) = b (n-3) := by
  have p : prev n i<n := by unfold prev;split <;> omega
  have t : after n (prev n i)=i := by
    unfold after prev
    split <;> split <;> omega
  have h := BitRuns.original n (prev n i) hn p true
  rw [t] at h
  refine Eq.trans ?_ h
  apply Labelled.eq_total
  intro w _
  rw [entering,read n i hn hi w,read n _ hn p w,Bool.and_comm]
  rfl
theorem correction (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => (r n (chosen n w):Int)) = (n:Int)*b (n-3) := by
  unfold r
  simp only [Labelled.mass]
  rw [swap]
  have h := constant (List.range n) (b (n-3))
  rw [List.length_range] at h
  refine Eq.trans ?_ h
  apply Labelled.eq_total
  exact fun i m => entry n i hn (List.mem_range.mp m)
theorem pointwise (n : Nat) (w : W) :
    (cost n w:Int)+2*(missing n w:Int)=
      (n:Int)*((n-3:Nat):Int)+(r n (chosen n w):Int) := by
  have a := skips n w
  unfold cost
  rw [←Int.natCast_mul n (n-3),←BitPairs.size]
  unfold chosen
  omega
noncomputable def lead (n : Nat) := 2*(n:Int)*(2*convolution n-b (n-3))
theorem original (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => (cost n w:Int)) =
      b n*((n:Int)*((n-3:Nat):Int))-(n:Int)*(2*convolution n-b (n-3)) := by
  have e := Labelled.eq_total (solutions 2 n) _ _ (fun w _ => pointwise n w)
  rw [sum_add,sum_add,scale,average,constant,correction n hn] at e
  unfold b at *
  grind
theorem seven : convolution 7=16 ∧ b 4=3 ∧ lead 7=406 := by
  have a := value 2 (by decide)
  have c := value 3 (by decide)
  have d := value 4 (by decide)
  have e := value 5 (by decide)
  have h : b 2=1 ∧ b 3=1 ∧ b 4=3 ∧ b 5=5 := by
    simp only [Int.reducePow] at *
    omega
  have k : convolution 7=16 := by
    change b 2*b 5+(b 3*b 4+(b 4*b 3+(b 5*b 2+0)))=16
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    decide
  refine ⟨k,h.2.2.1,?_⟩
  rw [lead,k,show 7-3=4 by decide,h.2.2.1]
  decide
end BitCost
end
section
-- Anchors
open Lean.Grind Cuts Arcs Labelled Strata Sieve Frieze
open scoped Classical
namespace Anchors
variable {R : Type} [CommRing R]
def shift (w : List R) := w.drop 1 ++ w.take 1
def unshift (w : List R) := w.drop (w.length-1) ++ w.take (w.length-1)
omit [CommRing R] in
theorem shift_len (w : List R) : (shift w).length = w.length := by
  simp [shift]; omega
omit [CommRing R] in
theorem back_shift (w : List R) : unshift (shift w) = w := by
  unfold unshift
  rw [shift_len]
  cases w with
  | nil => rfl
  | cons a t => simp [shift]
omit [CommRing R] in
theorem shift_back (w : List R) : shift (unshift w)=w := by
  cases w with
  | nil => rfl
  | cons a t =>
    have h : ((a::t).drop ((a::t).length-1)).length = 1 := by simp
    let l := (a::t).drop ((a::t).length-1)
    change (l ++ _).drop 1 ++ (l ++ _).take 1 = _
    change l.length=1 at h
    rw [← h,List.drop_left,List.take_left]
    rw [h]
    exact List.take_append_drop _ _
theorem shift_ok (w : List R) : solution (shift w) ↔ solution w := by
  constructor
  · intro e
    simpa only [List.take_append_drop] using rotate (w.drop 1) (w.take 1) e
  · intro h
    exact rotate _ _ (by rw [List.take_append_drop];exact h)
def path (P : Mat R) : List R → List (R × R)
  | [] => []
  | x::t => top (nextFrame P x)::path (nextFrame P x) t
def route (P : Mat R) (w : List R) := path P (shift w)
theorem itinerary (P : Mat R) (w : List R) : follows P (shift w) (route P w) :=
  by
    unfold route
    generalize shift w = u
    induction u generalizing P with
    | nil => trivial
    | cons x t ih => exact ⟨Or.inl rfl,ih _⟩
theorem graph_walk (P : Mat R) (h : oriented P) (w : List R) (s : solution w) :
    closed P (route P w) ∧ (route P w).length = w.length := by
  have g := itinerary P w
  exact ⟨(closed_iff P h _ _ g).mpr ((shift_ok _).mpr s),
    (follow_data P P h ⟨.inl rfl,.inl rfl⟩ _ _ g).2.1.symm.trans (shift_len w)⟩
theorem injective (P : Mat R) (h : oriented P) (u v : List R)
    (e : Cuts.equiv (route P u) (route P v)) : u=v := by
  have a := (same_classes P _ _ _ (itinerary P u)).mpr e
  have b := unique_word P h _ _ _ a (itinerary P v)
  simpa only [back_shift] using congrArg unshift b
theorem onto (P : Mat R) (h : oriented P) (z : List (R × R)) (g : closed P z) :
    ∃ w, solution w ∧ w.length=z.length ∧ Cuts.equiv (route P w) z ∧
      ∀ v, Cuts.equiv (route P v) z → v=w := by
  obtain ⟨u,f,s,k,d⟩ := closed_lift P h z g
  refine ⟨unshift u, (shift_ok _).mp (by rw [shift_back];exact s),?_,?_,?_⟩
  · rw [←shift_len,shift_back,k]
  · rw [← same_classes _ _ _ _ (itinerary P _),shift_back]
    exact f
  · intro v e
    have t := d _ ((same_classes _ _ _ _ (itinerary P v)).mpr e)
    rw [t,back_shift]
def edgeAt (P : Mat R) (z : List (R × R)) (d : Nat × Nat) :=
  sign (cross (bot (lastFrame P (z.take d.1))) (top (lastFrame P (z.take (d.2-1)))))
theorem labelled (P : Mat R) (h : oriented P) (w : List R)
    (z : List (R × R)) (f : follows P (shift w) z) (i j : Nat)
    (a : diagonal w.length i j) : edgeAt P z (i,j) ↔ flag w (i,j) = true := by
  let n := j-i-1
  let s := shift w
  have sl : s.length=w.length := shift_len _
  have zl : z.length=w.length := (follow_data P P h ⟨.inl rfl,.inl rfl⟩ _ _ f).2.1.symm.trans sl
  unfold diagonal at a
  have cut (t : List R) : t.take i ++ (t.drop i).take n ++ (t.drop i).drop n = t := by
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have p (t : List (R × R)) : t.take i ++ (t.drop i).take n ++ (t.drop i).drop n = t := by
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have eq : (s.drop i).take n = middle w (i,j) := by
    simp only [s,shift,List.drop_append_of_le_length (show i≤(w.drop 1).length by simp;omega),
      List.drop_drop]
    rw [List.take_append_of_le_length (by simp only [List.length_drop,n];omega)]
    simp [middle,n,Nat.add_comm]
  have e := arc P h (s.take i) ((s.drop i).take n) ((s.drop i).drop n)
    (z.take i) ((z.drop i).take n) ((z.drop i).drop n)
    (by rw [cut,p];exact f) (by simp [sl,zl]) (by simp [sl,zl])
  rw [←List.take_add,show i+n=j-1 by unfold n;omega,eq] at e
  simpa only [flag,edgeAt,decide_eq_true_eq] using e
variable {p : Nat} [NeZero p]
abbrev D := Nat × Nat
def admissible (n : Nat) (s : List D) := ∀ d ∈ s, diagonal n d.1 d.2
noncomputable def fixed (n : Nat) (s : List D) (P : Mat (Fin p)) : Int :=
  (((solutions p n).map (route P)).filter (fun z => s.all (fun d => decide (edgeAt P z d)))).length
theorem fixed_count (n : Nat) (s : List D) (a : admissible n s)
    (P : Mat (Fin p)) (h : oriented P) : fixed n s P = allow p n s := by
  unfold fixed
  rw [List.filter_map,List.length_map,mass]
  apply eq_total
  intro w hw
  have len := ((sol_mem _ _ _).mp hw).1
  simp only [Function.comp_apply]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact forall_congr' fun d => forall_congr' fun hd =>
    labelled _ h w _ (itinerary P w) _ _ (by rw [len]; exact a d hd)
noncomputable def hom (E : List (Mat (Fin p))) (n : Nat) (s : List D) :=
  total E (fixed n s)
theorem all_edges (n : Nat) (s : List D) (a : admissible n s)
    (E : List (Mat (Fin p))) (h : ∀ P ∈ E, oriented P) :
    hom E n s = (E.length : Int)*allow p n s := by
  rw [← Farey.entries]
  exact eq_total _ _ _ fun P m => fixed_count n s a P (h P m)
theorem list_valid (n : Nat) (s : List D) (m : s ∈ subsets (Diagonals.testList n)) :
    admissible n s := by
  rintro ⟨i,j⟩ h
  exact (Diagonals.exact_tests _ _ _).mp (((Diagonals.subset_spec _ _).mp m).subset h)
theorem sieve (odd : p%2=1) (n : Nat) (hn : 5≤n)
    (P : Mat (Fin 2)) (bp : oriented P)
    (E : List (Mat (Fin p))) (h : ∀ Q ∈ E, oriented Q) :
    (E.length : Int)*(((solutions p n).filter rr).length : Int) =
      total (subsets (Diagonals.testList n)) (fun s =>
        (if s=[] then 0 else -alt s)*hom E n s) ∧
    (E.length : Int)*(((solutions (2*p) n).filter (oc p)).length : Int) =
      total (subsets (Diagonals.testList n)) (fun s =>
        -alt s*((solutions 2 n).length-fixed n s P)*hom E n s) := by
  rw [ordinary,obstruction odd n hn,←scale,←scale]
  constructor
  · apply eq_total
    intro s m
    rw [all_edges n s (list_valid _ _ m) E h]
    grind
  · apply eq_total
    intro s m
    rw [all_edges n s (list_valid _ _ m) E h,fixed_count n s (list_valid _ _ m) P bp]
    grind
end Anchors
end
section
-- BitColour
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
namespace BitColour
abbrev C := Fin 2 × Fin 2
def red : C := (0,1)
def blue : C := (1,0)
def green : C := (1,1)
def col (w : W) (i : Nat) := bot (lastFrame I ((Anchors.route I w).take i))
theorem base : oriented I := by rfl
theorem adj (P : B) (z : List C) (o : sign (cross (bot P) (top P))) (a : walks P z)
    (i : Nat) :
    sign (cross (bot (lastFrame P (z.take i))) (top (lastFrame P (z.take i)))) := by
  induction z generalizing P i with
  | nil => simpa [lastFrame]
  | cons x z ih =>
    cases i with
    | zero => exact o
    | succ i => exact ih (appendV P x) a.1 a.2 i
theorem step (P : B) (z : List C) (i : Nat) (hi : i < z.length) :
    bot (lastFrame P (z.take (i+1))) = top (lastFrame P (z.take i)) := by
  induction z generalizing P i with
  | nil => simp at hi
  | cons x z ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (appendV P x) i (by simpa using hi)
theorem first (w : W) (h : solution w) (hp : 1≤w.length) :
    col w 0=red ∧ col w 1=blue ∧ col w w.length=red := by
  have a := Anchors.graph_walk I base w h
  refine ⟨rfl,step _ _ 0 (by rw [a.2];exact hp),?_⟩
  unfold col
  rw [←a.2,List.take_length]
  exact a.1.2.2.elim id (fun e => e)
theorem valid (w : W) (h : solution w) (i : Nat) : col w i≠(0,0) := by
  have g := (Anchors.graph_walk I base w h).1.1
  exact ((binary_edges _ _).mp (adj I _ (.inl base) g i)).1
theorem next (w : W) (h : solution w) (i : Nat) (hi : i<w.length) :
    col w i ≠ col w (i+1) := by
  have a := Anchors.graph_walk I base w h
  rw [col,col,step _ _ i (by rw [a.2];exact hi)]
  exact ((binary_edges _ _).mp (adj I _ (.inl base) a.1.1 i)).2.2
theorem read (w : W) (h : solution w) (i j : Nat) (p : Frieze.diagonal w.length i j) :
    Arcs.flag w (i,j) = true ↔ col w i ≠ col w j := by
  have a := Anchors.graph_walk I base w h
  have b := Anchors.labelled I base w _ (Anchors.itinerary I w) i j p
  rw [←b,Anchors.edgeAt,binary_edges]
  have u : bot (lastFrame I ((Anchors.route I w).take j)) =
      top (lastFrame I ((Anchors.route I w).take (j-1))) := by
    unfold Frieze.diagonal at p
    exact (show j-1+1=j by omega) ▸ step I _ (j-1) (by rw [a.2];omega)
  dsimp only
  rw [←u]
  exact and_iff_right (valid w h i) |>.trans (and_iff_right (valid w h j))
end BitColour
end
section
-- SquarePairs
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
namespace SquarePairs
def border (k : Nat) := (List.range (k-1)).map (fun i => (i,i+1)) ++ [(0,k-1)]
def upper (k : Nat) := testList k ++ border k
def square (k : Nat) := cart (List.range k) (List.range k)
def self (k : Nat) := (List.range k).map (fun i => (i,i))
theorem edge (k i j : Nat) :
    (i,j) ∈ border k ↔ (i+1=j ∧ j<k) ∨ (i=0 ∧ j=k-1) := by
  rw [border,List.mem_append,List.mem_map]
  simp only [List.mem_range,Prod.mk.injEq,List.mem_singleton]
  apply or_congr_left
  constructor
  · rintro ⟨u,a,b,c⟩;omega
  · intro h;exact ⟨i,by omega,rfl,h.1⟩
theorem upper_mem (k i j : Nat) (hk : 3≤k) :
    (i,j) ∈ upper k ↔ i<j ∧ j<k := by
  rw [upper,List.mem_append,exact_tests,edge,Frieze.diagonal]
  omega
theorem upper_nd (k : Nat) (hk : 3≤k) : (upper k).Nodup := by
  rw [upper,List.nodup_append]
  refine ⟨no_repetition k,?_,?_⟩
  · rw [border,List.nodup_append]
    refine ⟨nodup_map _ _ List.nodup_range (by simp),by simp,?_⟩
    rintro ⟨i,j⟩ h b g rfl
    simp at h g
    omega
  · rintro ⟨i,j⟩ h b g rfl
    rw [exact_tests,Frieze.diagonal] at h
    rw [edge] at g
    omega
theorem rev_mem (k i j : Nat) (hk : 3≤k) :
    (i,j) ∈ (upper k).map Prod.swap ↔ j<i ∧ i<k := by
  rw [List.mem_map,←upper_mem k j i hk]
  constructor
  · rintro ⟨⟨u,v⟩,m,e⟩
    cases e
    exact m
  · exact fun m => ⟨_,m,rfl⟩
theorem self_mem (k i j : Nat) : (i,j) ∈ self k ↔ i=j ∧ i<k := by
  simp [self]
  omega
theorem permute (k : Nat) (hk : 3≤k) :
    (square k).Perm (upper k ++ (upper k).map Prod.swap ++ self k) := by
  have a := upper_nd k hk
  have c : ((upper k).map Prod.swap).Nodup := by
    apply nodup_map _ _ a
    rintro ⟨i,j⟩ _ ⟨u,v⟩ _ e
    cases e
    rfl
  have d : (upper k ++ (upper k).map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨a,c,?_⟩
    rintro ⟨i,j⟩ u b v rfl
    rw [upper_mem k _ _ hk] at u
    rw [rev_mem k _ _ hk] at v
    omega
  have x : (upper k ++ (upper k).map Prod.swap ++ self k).Nodup := by
    refine List.nodup_append.mpr ⟨d,nodup_map _ _ List.nodup_range (by simp),?_⟩
    rintro ⟨i,j⟩ m b g rfl
    rw [List.mem_append,upper_mem k _ _ hk,rev_mem k _ _ hk] at m
    rw [self_mem] at g
    omega
  apply (List.perm_ext_iff_of_nodup (cart_nd _ _ List.nodup_range List.nodup_range) x).mpr
  rintro ⟨i,j⟩
  rw [cart_mem,List.mem_range,List.mem_range,List.mem_append,List.mem_append,
    upper_mem k _ _ hk,rev_mem k _ _ hk,self_mem]
  omega
end SquarePairs
end
section
-- Frequencies
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
namespace Frequencies
def mark (w : W) (x : C) (i : Nat) := hit (decide (col w i=x))
def N (w : W) (k : Nat) (x : C) := total (List.range k) (mark w x)
def sq (w : W) (k : Nat) :=
  N w k red*N w k red + N w k blue*N w k blue + N w k green*N w k green
def alike (w : W) (e : D) := hit (decide (col w e.1=col w e.2))
def unlike (w : W) (e : D) := hit (decide (col w e.1≠col w e.2))
theorem unit (w : W) (h : solution w) (i : Nat) :
    mark w red i+mark w blue i+mark w green i=1 :=
  (show ∀ a b : Fin 2, let x : C := (a,b); x≠(0,0) →
    hit (decide (x=BitColour.red))+hit (decide (x=blue))+hit (decide (x=green))=1 by
      decide +kernel) (col w i).1 (col w i).2 (valid w h i)
theorem sum (w : W) (h : solution w) (k : Nat) :
    N w k red + N w k blue + N w k green = (k:Int) := by
  unfold N
  rw [←sum_add,←sum_add]
  simp only [unit w h,constant,List.length_range,Int.mul_one]
theorem coincidence (w : W) (h : solution w) (i j : Nat) :
    alike w (i,j)=mark w red i*mark w red j+mark w blue i*mark w blue j+
      mark w green i*mark w green j :=
  (show ∀ a b c d : Fin 2, let x : C := (a,b); let y : C := (c,d); x≠(0,0) → hit (decide (x=y)) =
    hit (decide (x=BitColour.red))*hit (decide (y=BitColour.red))+
    hit (decide (x=blue))*hit (decide (y=blue))+
    hit (decide (x=green))*hit (decide (y=green)) by decide +kernel)
    (col w i).1 (col w i).2 (col w j).1 (col w j).2 (valid w h i)
theorem prod (k : Nat) (f : Nat → Int) :
    total (square k) (fun z => f z.1*f z.2) =
    total (List.range k) f*total (List.range k) f := by
  rw [square,rect]
  simp only [scale]
  conv =>
    lhs
    arg 2
    ext x
    rw [Int.mul_comm]
  rw [scale]
theorem diag (w : W) (h : solution w) (k : Nat) :
    total (square k) (alike w)=sq w k := by
  unfold sq N
  rw [←prod,←prod,←prod,←sum_add,←sum_add]
  apply Labelled.eq_total
  rintro ⟨i,j⟩ _
  exact coincidence w h i j
theorem all_pairs (w : W) (h : solution w) (k : Nat) :
    sq w k+total (square k) (unlike w) = (k:Int)*k := by
  rw [←diag w h,←sum_add]
  have e : (fun a : D => alike w a+unlike w a)=(fun _ => (1:Int)) := by
    funext a
    simp [alike,unlike,hit]
    split <;> simp_all
  rw [e,constant,square,cart_size,List.length_range,Int.natCast_mul,Int.mul_one]
theorem step_count (w : W) (k : Nat) (x : C) :
    N w (k+1) x = N w k x+mark w x k := by
  simp [N,total,List.range_succ]
theorem bounds (w : W) (h : solution w) (x : C) (k : Nat) (hk : k≤w.length) :
    0≤N w k x ∧ 2*N w k x≤(k:Int)+1 := by
  match k with
  | 0 => simp [N,total]
  | 1 => simp [N,total,List.range_succ,mark,hit];split <;> decide
  | k+2 =>
    have e := bounds w h x k (by omega)
    have u := BitColour.next w h k (by omega)
    rw [step_count,step_count]
    simp only [mark,hit,decide_eq_true_eq]
    split <;> split <;> first | omega | grind
end Frequencies
end
section
-- BitSquare
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
namespace BitSquare
noncomputable def subcuts (k : Nat) (w : W) := (testList k).filter (Arcs.flag w)
theorem diag_mono (k n i j : Nat) (h : k≤n) (m : (i,j)∈testList k) :
    Frieze.diagonal n i j := by
  rw [exact_tests,Frieze.diagonal] at m
  unfold Frieze.diagonal
  omega
theorem contained (w : W) (k n : Nat) (hk : k≤n) :
    (subcuts k w).Nodup ∧ subcuts k w ⊆ chosen n w := by
  refine ⟨List.Nodup.sublist List.filter_sublist (no_repetition k),?_⟩
  rintro ⟨i,j⟩ a
  obtain ⟨m,f⟩ := List.mem_filter.mp a
  exact List.mem_filter.mpr ⟨(exact_tests _ _ _).mpr (diag_mono k n i j hk m),f⟩
theorem join {X : Type} (l m : List X) (f : X → Int) :
    total (l++m) f=total l f+total m f := by simp [total]
theorem ordered (k : Nat) (hk : 3≤k) (w : W) :
    total (square k) (unlike w)=2*total (upper k) (unlike w) := by
  have s : total (self k) (unlike w)=0 := by
    have e := constant (List.range k) 0
    simp [total] at e
    simp [e,self,total,List.map_map,Function.comp_def,unlike,hit]
  have e : total ((upper k).map Prod.swap) (unlike w)=total (upper k) (unlike w) := by
    simp only [total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,j⟩ _
    simp [unlike,hit,ne_comm]
  rw [perm_total (permute k hk),join,join,e,s]
  omega
theorem corners (w : W) (h : solution w) (k : Nat) (le : k≤w.length) :
    total (border k) (unlike w) =
      ((k-1:Nat):Int)+unlike w (0,k-1) := by
  rw [border,join]
  have a : total ((List.range (k-1)).map (fun i => (i,i+1))) (unlike w) =
      total (List.range (k-1)) (fun _ => (1:Int)) := by
    simp only [total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i m
    rw [List.mem_range] at m
    simp [unlike,hit,BitColour.next w h i (by omega)]
  rw [a,constant,List.length_range,Int.mul_one]
  simp [total]
theorem identity (w : W) (h : solution w) (k : Nat) (hk : 3≤k) (le : k≤w.length) :
    sq w k+2*((subcuts k w).length+((k-1:Nat):Int)+unlike w (0,k-1)) = (k:Int)*k := by
  have a : total (testList k) (unlike w) = ((subcuts k w).length:Int) := by
    rw [subcuts,Labelled.mass]
    apply Labelled.eq_total
    rintro ⟨i,j⟩ m
    simp only [unlike,hit,decide_eq_true_eq,BitColour.read w h i j (diag_mono k _ i j le m)]
  have u := all_pairs w h k
  rw [ordered k hk,upper,join,corners w h k le,a] at u
  omega
theorem full (w : W) (n : Nat) (hw : w ∈ solutions 2 n) (hn : 3≤n) :
    sq w n + 2*(chosen n w).length + 2*(n:Int) = (n:Int)*n := by
  obtain ⟨l,h⟩ := (sol_mem 2 n w).mp hw
  have c := BitColour.next w h (n-1) (by omega)
  have a := first w h (by omega)
  rw [show n-1+1=w.length by omega,a.2.2,←a.1] at c
  have e : unlike w (0,n-1)=1 := by simp [unlike,hit,Ne.symm c]
  have t := identity w h n hn (by omega)
  rw [e] at t
  unfold subcuts at t
  unfold chosen
  omega
end BitSquare
end
section
-- BitSpread
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
namespace BitSpread
def Z3 (w : W) (k : Nat) := 3*sq w k-(k:Int)*k
noncomputable def loss (n : Nat) (w : W) := 2*(n:Int)*n-3*(cost n w:Int)
theorem variance (w : W) (h : solution w) (k : Nat) :
    let x := N w k BitColour.red
    let y := N w k blue
    let z := N w k green
    Z3 w k=(x-y)^2+(y-z)^2+(z-x)^2 ∧
      3*Z3 w k=(3*x-k)^2+(3*y-k)^2+(3*z-k)^2 := by
  dsimp only
  have a := Frequencies.sum w h k
  unfold Z3 sq
  rw [←a]
  constructor <;> grind
theorem upper (w : W) (h : solution w) (k : Nat) (le : k≤w.length) :
    2*sq w k≤(k:Int)*(k+1) := by
  have a (c : C) : 2*(N w k c*N w k c)≤N w k c*(k+1) := by
    have t := bounds w h c k le
    have u := Int.mul_le_mul_of_nonneg_left t.2 t.1
    rwa [show 2*(N w k c*N w k c)=N w k c*(2*N w k c) by grind]
  have e : (k:Int)*(k+1)=
      N w k BitColour.red*(k+1)+N w k blue*(k+1)+N w k green*(k+1) := by
    rw [←Int.add_mul,←Int.add_mul,Frequencies.sum w h]
  rw [e,sq]
  have u := a BitColour.red
  have v := a blue
  have t := a green
  omega
theorem tail (n k : Nat) (w : W) (hw : w∈solutions 2 n) (hk : 3≤k) (le : k≤n) :
    (subcuts k w).Nodup ∧ subcuts k w ⊆ chosen n w ∧
    (k:Int)*k-5*(k:Int) ≤ 4*((subcuts k w).length:Int) := by
  have a := contained w k n le
  obtain ⟨l,h⟩ := (sol_mem 2 n w).mp hw
  refine ⟨a.1,a.2,?_⟩
  have e := BitSquare.identity w h k hk (by omega)
  have b := upper w h k (by omega)
  rw [Int.mul_add,Int.mul_one] at b
  have c : unlike w (0,k-1)≤1 := by unfold unlike hit;split <;> decide
  omega
theorem control (n : Nat) (w : W) (hw : w∈solutions 2 n) (hn : 3≤n) :
    0≤Z3 w n ∧ Z3 w n≤loss n w ∧ loss n w≤2*((n:Int)*n) ∧
    3*(2*((chosen n w).length:Int))=2*((n:Int)*n)-6*(n:Int)-Z3 w n := by
  have t := (variance w ((sol_mem 2 n w).mp hw).2 n).1
  have e : 0≤Z3 w n := by
    rw [t]
    exact Int.add_nonneg (Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)) (Int.sq_nonneg _)
  have g := BitSquare.full w n hw hn
  have a : r n (chosen n w)≤n := by
    have d := List.length_filter_le (entering n (chosen n w)) (List.range n)
    rwa [List.length_range] at d
  refine ⟨e,?_⟩
  unfold Z3 loss cost
  rw [show 2*(n:Int)*n=2*((n:Int)*n) by grind]
  omega
end BitSpread
end
section
-- BitError
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
namespace BitError
theorem parity (k : Nat) : (-1:Int)^k=1 ∨ (-1:Int)^k= -1 := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => rw [Int.pow_succ];omega
theorem positive (k : Nat) (hk : 3≤k) : 0<b k ∧ (2:Int)^k≤8*b k := by
  have a := value k (by omega)
  have g := parity k
  have h : (8:Int)≤2^k := by
    obtain ⟨t,rfl⟩ : ∃ t,k=t+3 := ⟨k-3,by omega⟩
    rw [Int.pow_add]
    have u : 0<(2:Int)^t := Int.pow_pos (by decide)
    omega
  omega
theorem point (d e : Nat) (hd : 1≤d) (he : 1≤e) :
    let y := 6*(b d*b e)-b (d+e);
    -(2^d+2^e)≤y ∧ y≤2^d+2^e := by
  have a := value d hd
  have c := value e he
  have f := value (d+e) (by omega)
  rw [Int.pow_add,Int.pow_add] at f
  have p : 0<(2:Int)^d := Int.pow_pos (by decide)
  have q : 0<(2:Int)^e := Int.pow_pos (by decide)
  have u : 6*(6*(b d*b e)-b (d+e))=
      2*(2^d*(-1)^e+2^e*(-1)^d+(-1)^d*(-1)^e) := by
    rw [show 6*(6*(b d*b e)-b (d+e))=(6*b d)*(6*b e)-6*b (d+e) by grind,a,c,f]
    grind
  dsimp only
  rcases parity d with z|z <;> rcases parity e with t|t <;>
    rw [z,t] at u <;> omega
theorem mono {X : Type} (l : List X) (f g : X → Int) (a : ∀ x∈l, f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    have u := ih (fun y m => a y (List.mem_cons_of_mem x m))
    simp only [total,List.map_cons,List.sum_cons] at *
    exact Int.add_le_add (a x (by simp)) u
theorem geom (t : Nat) :
    total (List.range' 2 t) (fun i => (2:Int)^i) = 2^(2+t)-4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range'_1_concat,join,ih,←Nat.add_assoc,Int.pow_succ]
    simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
theorem reverse (n : Nat) :
    ((gapsOf n).map (fun i => n-i)).Perm (gapsOf n) := by
  have nd : (gapsOf n).Nodup := List.nodup_range'
  apply (List.perm_ext_iff_of_nodup (nodup_map _ _ nd ?_) nd).mpr
  · intro d
    rw [List.mem_map,distances]
    constructor
    · rintro ⟨a,h,e⟩
      rw [distances] at h
      omega
    · intro a
      exact ⟨n-d,(distances _ _).mpr (by omega),by omega⟩
  · intro i hi j hj e
    rw [distances] at hi hj
    omega
theorem budget (n : Nat) (hn : 3≤n) :
    6*convolution n≤((n:Int)-3)*b n+8*b n := by
  have a := perm_total (reverse n) (fun i => (2:Int)^i)
  have u : total (gapsOf n) (fun i => (2:Int)^(n-i))=total (gapsOf n) (fun i => (2:Int)^i) := by
    simpa only [total,List.map_map,Function.comp_def] using a
  have h := mono (gapsOf n) (fun d => 6*(b d*b (n-d))) (fun d => b n+(2^d+2^(n-d))) (by
    intro d m
    rw [distances] at m
    have t := (point d (n-d) (by omega) (by omega)).2
    rw [show d+(n-d)=n by omega] at t
    omega)
  rw [scale,sum_add,sum_add,u,constant] at h
  unfold gapsOf at h
  rw [List.length_range',Int.natCast_sub hn,show ((3:Nat):Int)=3 by rfl,geom] at h
  have f := (positive n hn).2
  rw [show n=(2+(n-3))+1 by omega,Int.pow_succ] at f
  rw [show 2+(n-3)+1=n by omega] at f
  unfold convolution gapsOf
  omega
end BitError
end
section
-- BitMoments
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace BitMoments
theorem first_moment (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (loss n)≤14*(n:Int)*b n := by
  have u : total (solutions 2 n) (loss n) +
      3*total (solutions 2 n) (fun w => (cost n w:Int)) =
      b n*(2*(n:Int)*n) := by
    rw [←scale,←sum_add]
    have e (w : W) : loss n w+3*(cost n w:Int)=2*(n:Int)*n := by unfold loss;omega
    simp only [e,constant,b]
  rw [BitCost.original _ hn,Int.natCast_sub (show 3≤n by omega),
    show ((3:Nat):Int)=3 by rfl] at u
  have h := Int.mul_le_mul_of_nonneg_left (budget n (by omega)) (Int.natCast_nonneg n)
  have z : 0≤(n:Int)*b (n-3) :=
    Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg _)
  grind
theorem squares (n : Nat) (hn : 7≤n) (f : W → Int)
    (h : ∀ w ∈ solutions 2 n, 0≤f w ∧ f w≤loss n w) :
    total (solutions 2 n) (fun w => f w^2) ≤ 28*(n:Int)^3*b n := by
  have e := mono (solutions 2 n) (fun w => f w^2) (fun w => (2*((n:Int)*n))*loss n w) (by
    intro w m
    have a := h w m
    have d := (control n w m (by omega)).2.2.1
    rw [show f w^2=f w*f w by grind]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left a.2 a.1)
      (Int.mul_le_mul_of_nonneg_right (Int.le_trans a.2 d) (Int.le_trans a.1 a.2)))
  rw [scale] at e
  have g := Int.mul_le_mul_of_nonneg_left (first_moment n hn)
    (show 0≤2*((n:Int)*n) by rw [show (n:Int)*n=(n:Int)^2 by grind];exact Int.mul_nonneg (by decide) (Int.sq_nonneg _))
  exact Int.le_trans e (Int.le_trans g (by apply Int.le_of_eq;grind))
theorem original (n : Nat) (hn : 7≤n) :
    0<b n ∧
    total (solutions 2 n) (fun w => Z3 w n) ≤ 14*(n:Int)*b n ∧
    total (solutions 2 n) (fun w => Z3 w n^2) ≤ 28*(n:Int)^3*b n ∧
    total (solutions 2 n) (loss n)≤14*(n:Int)*b n ∧
    total (solutions 2 n) (fun w => loss n w^2)≤28*(n:Int)^3*b n := by
  have u := first_moment n hn
  have h (w : W) (m : w∈solutions 2 n) := control n w m (by omega)
  exact ⟨(positive n (by omega)).1,
    Int.le_trans (mono _ _ _ (fun w m => (h w m).2.1)) u,
    squares n hn (fun w => Z3 w n) (fun w m => ⟨(h w m).1,(h w m).2.1⟩),u,
    squares n hn (loss n) (fun w m =>
      ⟨Int.le_trans (h w m).1 (h w m).2.1,Int.le_refl _⟩)⟩
end BitMoments
end
section
-- ThreePaths
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace ThreePaths
def paths (y : C) : Nat → C → Int
  | 0 => fun x => hit (decide (x=y))
  | d+1 => fun x => total [BitColour.red,blue,green] (fun z =>
      hit (decide (x≠z))*paths y d z)
theorem colours (x : C) (h : x≠(0,0)) : x=BitColour.red ∨ x=blue ∨ x=green :=
  (show ∀ a c : Fin 2, (a,c)≠(0,0) →
    (a,c)=BitColour.red ∨ (a,c)=blue ∨ (a,c)=green by decide +kernel) x.1 x.2 h
theorem transition (x y : C) (hx : x≠(0,0)) (hy : y≠(0,0)) (r s : Int) :
    total [BitColour.red,blue,green] (fun z => hit (decide (x≠z))*
      (if z=y then r else s)) = if x=y then 2*s else r+s := by
  rcases colours x hx with rfl|rfl|rfl <;> rcases colours y hy with rfl|rfl|rfl <;>
    simp [total,hit,BitColour.red,blue,green] <;> omega
theorem one (x y : C) (hx : x≠(0,0)) (hy : y≠(0,0)) :
    paths y 1 x=if x=y then 2*b 1 else b 2 := by
  have u := value 1 (by decide)
  have v := value 2 (by decide)
  have h : b 1=0 ∧ b 2=1 := by omega
  rw [paths,h.1,h.2]
  have a := transition x y hx hy 1 0
  simpa only [paths,hit,decide_eq_true_eq,Int.mul_zero,Int.add_zero] using a
theorem formula (y : C) (hy : y≠(0,0)) (d : Nat) (hd : 1≤d) (x : C) (hx : x≠(0,0)) :
    paths y d x = if x=y then 2*b d else b (d+1) := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; exact one x y hx hy
    have a : b (d+1+1)=2*b d+b (d+1) := by
      have j := value d (by omega)
      have k := value (d+1) (by omega)
      have l := value (d+1+1) (by omega)
      rw [Int.pow_succ,Int.pow_succ] at k
      rw [Int.pow_succ,Int.pow_succ,Int.pow_succ (-1) (d+1),Int.pow_succ (-1) d] at l
      omega
    rw [paths,a,←transition x y hx hy (2*b d) (b (d+1))]
    apply Labelled.eq_total
    intro z m
    have g : z≠(0,0) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide
    rw [ih (by omega) z g]
theorem gap (n i j : Nat) (hi : i<j) (hj : j<n) (x : C) (hx : x≠(0,0)) :
    6*total (solutions 2 n) (fun w => hit (decide (col w i=col w j))) =
      3*paths x (j-i) x*paths x (n-(j-i)) x := by
  have u : total (solutions 2 n) (fun w => hit (decide (col w i=col w j))) =
      total (solutions 2 n) (fun w => hit (!Arcs.flag w (i,j))) := by
    apply Labelled.eq_total
    intro w m
    obtain ⟨l,h⟩ := (sol_mem 2 n w).mp m
    by_cases a : Frieze.diagonal w.length i j
    · simp [hit,show (!Arcs.flag w (i,j))=true ↔ col w i=col w j by
        rw [Bool.not_eq_true',←Bool.not_eq_true,BitColour.read w h _ _ a];simp]
    · unfold Frieze.diagonal at a
      rw [BitMove.straight w i j hi (by omega),Bool.not_not]
      rcases (show j=i+1 ∨ i=0 ∧ j+1=w.length by omega) with rfl | ⟨rfl,g⟩
      · have t : BitGaps.equal 1 (rot w (i+1))=false := by
          have z := BitMove.length w (i+1)
          obtain ⟨y,v,t⟩ := List.length_pos_iff_exists_cons.mp (show 0<(rot w (i+1)).length by omega)
          rw [t]
          exact (show ∀ a : Fin 2, BitGaps.equal 1 [a]=false by decide +kernel) y
        simp [t,BitColour.next w h i (by omega)]
      · have t := (first w h (by omega)).2.2.trans (first w h (by omega)).1.symm
        have q := BitColour.next w h j (by omega)
        rw [g,t] at q
        have u := BitMove.reverse w 0 j hi (by omega) h
        rw [show w.length-(j-0)=1 by omega,g,BitMove.end_turn] at u
        rw [u]
        obtain ⟨y,v,rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0<w.length by omega)
        simp [Ne.symm q,show BitGaps.equal 1 (y::v)=false from (show ∀ a : Fin 2, BitGaps.equal 1 [a]=false by decide +kernel) y]
  rw [u,BitMove.diagonal _ _ _ hi hj,formula x hx (j-i) (by omega) x hx,
    formula x hx (n-(j-i)) (by omega) x hx,ite_eq_left rfl,ite_eq_left rfl]
  grind
end ThreePaths
end
section
-- ThreeRuns
open Cuts Sieve Strata BitMass BitPairs BitCost Diagonals
open Binary (I B)
open scoped Classical
open BitColour
open SquarePairs
open Frequencies
open BitSquare
open BitSpread BitAverage
open BitError
namespace ThreeRuns
def five (w : W) := col w 0=BitColour.red ∧ col w 1=blue ∧ col w 2=BitColour.red ∧
  col w 3=green ∧ col w 4=blue
theorem forced (n : Nat) (w : W) (hw : w∈solutions 2 n) (hn : 7≤n) :
    BitRuns.event false (Arcs.flag w (0,3)) (Arcs.flag w (1,4))=true ↔ five w := by
  obtain ⟨l,h⟩ := (sol_mem 2 n w).mp hw
  have c := first w h (by omega)
  have p := BitColour.read w h 0 3 (by unfold Frieze.diagonal;omega)
  have q := BitColour.read w h 1 4 (by unfold Frieze.diagonal;omega)
  change (Arcs.flag w (0,3) && !Arcs.flag w (1,4))=true ↔ five w
  rw [Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,p,q]
  unfold five
  rw [c.1,c.2.1]
  have a := BitColour.next w h 1 (by omega)
  rw [c.2.1] at a
  have t := BitColour.next w h 2 (by omega)
  have r := BitColour.next w h 3 (by omega)
  have j := ThreePaths.colours _ (valid w h 2)
  have k := ThreePaths.colours _ (valid w h 3)
  have u : BitColour.red ≠ green := by decide
  have v : blue≠green := by decide
  grind
theorem exits (n : Nat) (hn : 7≤n) :
    total (solutions 2 n) (fun w => hit (decide (five w))) =
    ThreePaths.paths BitColour.red (n-4) blue ∧
    ThreePaths.paths BitColour.red (n-4) blue=b (n-3) := by
  have a := ThreePaths.formula BitColour.red (by decide) (n-4) (by omega) blue (by decide)
  rw [ite_eq_right (by decide),show n-4+1=n-3 by omega] at a
  refine ⟨?_,a⟩
  have g := BitRuns.original n 0 hn (by omega) false
  rw [show BitRuns.after n 0=1 by simp [BitRuns.after];omega,
    show BitRuns.dia n 0=(0,3) by simp [BitRuns.dia];omega,
    show BitRuns.dia n 1=(1,4) by simp [BitRuns.dia];omega] at g
  rw [a,←g]
  apply Labelled.eq_total
  intro w h
  simp only [hit,decide_eq_true_eq,forced n w h hn]
theorem relabel (f : C → C) (inj : ∀ x y, f x=f y → x=y) (n : Nat) (w : W) (hw : w∈solutions 2 n) :
    ((testList n).filter (fun e => decide (f (col w e.1) ≠ f (col w e.2))))=chosen n w := by
  apply List.filter_congr
  rintro ⟨i,j⟩ m
  obtain ⟨l,h⟩ := (sol_mem 2 n w).mp hw
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BitColour.read w h i j (by rw [l];exact (exact_tests _ _ _).mp m)]
  exact ⟨fun a e => a (congrArg f e),fun a e => a (inj _ _ e)⟩
end ThreeRuns
end
section
-- Residues
open Lean.Grind Strata Cuts Sieve
open scoped Classical
namespace Residues
variable {p : Nat} [NeZero p]
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
theorem inverse_exists (hp : prime p) (a : Fin p) (h : a≠0) : ∃ b : Fin p, a*b=1 := by
  have na : 0 < a.val := by
    have ne : a.val ≠ 0 := fun e => h (Fin.ext e)
    omega
  have c : Nat.Coprime p a.val := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.val) with k|k
    · exact k
    · have t := Nat.gcd_dvd_right p a.val
      rw [k] at t
      have := Nat.le_of_dvd na t
      omega
  have le (x y : Fin p) (e : a*x=a*y) : x.val ≤ y.val := by
    have r := congrArg Fin.val e
    change (a.val*x.val)%p = (a.val*y.val)%p at r
    have t := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq r)
    rw [← Nat.mul_sub] at t
    have d := c.dvd_of_dvd_mul_left t
    by_cases k : 0<x.val-y.val
    · have := Nat.le_of_dvd k d
      omega
    · omega
  let l := (List.finRange p).map (a*·)
  have nd : l.Nodup := nodup_map _ _ (List.nodup_finRange _) (fun x _ y _ e =>
    Fin.ext (Nat.le_antisymm (le x y e) (le y x e.symm)))
  have m : 1 ∈ l := by
    by_cases u : 1 ∈ l
    · exact u
    have s := (List.nodup_cons.mpr ⟨u,nd⟩).length_le_of_subset
      (show (1::l) ⊆ List.finRange p from fun _ _ => List.mem_finRange _)
    simp [l] at s;omega
  obtain ⟨b,_,k⟩ := List.mem_map.mp m
  exact ⟨b,k⟩
noncomputable def inv (hp : prime p) (a : Fin p) : Fin p :=
  if h : a=0 then 0 else Classical.choose (inverse_exists hp a h)
theorem cancel (hp : prime p) (a : Fin p) (h : a≠0) : a*inv hp a=1 := by
  rw [inv,dite_eq_right h]
  exact Classical.choose_spec (inverse_exists hp a h)
theorem nontrivial (hp : prime p) : (0:Fin p)≠1 := by
  intro e
  have k := congrArg Fin.val e
  change 0 = 1%p at k
  rw [Nat.mod_eq_of_lt hp.1] at k
  omega
theorem involution (hp : prime p) (a : Fin p) : inv hp (inv hp a)=a := by
  by_cases h : a=0
  · simp [h,inv]
  have e := cancel hp a h
  have u := nontrivial hp
  have ne : inv hp a≠0 := by intro k;rw [k] at e;grind
  have b := cancel hp _ ne
  grind
noncomputable def power (hp : prime p) (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => inv hp (a ^ (n+1))
theorem neg_power (hp : prime p) (a : Fin p) (z : Int) :
    power hp a (-z) = inv hp (power hp a z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change a^0=inv hp (a^0)
      have e := cancel hp 1 (Ne.symm (nontrivial hp))
      rw [Semiring.pow_zero]; grind
    | succ n => rfl
  | negSucc n => exact (involution _ _).symm
end Residues
end
section
open Strata
open Binary (I)
namespace ListedColours
noncomputable def enumeration (n : Nat) := (solutions 2 n).map (Anchors.route I)
end ListedColours
end
section
open Cuts Sieve Farey Mixing
open scoped Classical
namespace WalkTotals

def state (p : Int) : Nat → Int × Int × Int × Int
  | 0 => (0,1,0,0)
  | k+1 =>
    let (a,b,c,r) := state p k
    (b*p,a,-(2*b+c),2*b+c+r*p)

def evalT (p n : Nat) : Int :=
  let (_,b,_,r) := state p (n-2)
  b+r

theorem evaluate {X : Type} [BEq X] {N : X → List X} {e d : X → X → Bool} {p : Int}
    (h : Laws N e d p) (k : Nat) :
    let (a,b,c,r) := state p k
    ∀ x y, Mixing.walks N e y k x = a*hit (x==y)+b*hit (e x y)+c*hit (d x y)+r := by
  induction k with
  | zero => intro x y; simp [Mixing.walks]
  | succ k ih =>
    rw [state]
    obtain ⟨a,b,c,r,q⟩ : ∃ a b c r, state p k=(a,b,c,r) := by
      rcases state p k with ⟨a,b,c,r⟩
      exact ⟨a,b,c,r,rfl⟩
    rw [q] at ih ⊢
    dsimp only at ih ⊢
    intro x y
    have u : total (N x) (fun z => hit (e z y))=p*hit (x==y)+2*(1-hit (d x y)) := h.common x y
    rw [Mixing.walks,show Mixing.walks N e y k = _ from funext fun z => ih z y]
    dsimp only
    rw [Distance.add,Distance.add,Distance.add,scale,scale,scale,Distance.const,h.degree,h.single,h.lines,u]
    grind

theorem count {K : Type} [Lean.Grind.Field K] (l : List K) (nd : l.Nodup)
    (full : ∀ t, t∈l) (odd : (2:K)≠0) (n : Nat) (hn : 2≤n) :
    Totals.count l n=evalT l.length n := by
  let x : Frame K := ⟨(1,0),(0,1),by unfold Cuts.cross;dsimp;grind⟩
  let y := Distance.prev x
  have a : sign (cross x.x y.x) := by
    have t := x.det
    simp only [sign,y,Distance.prev,cross,Cuts.flip] at *
    grind
  obtain ⟨a1,a2,a3⟩ := Distance.adjacent _ _ a
  have b := Distance.at_edge l nd full odd x y (n-2) a
  rw [show n-2+2=n by omega] at b
  have h := evaluate (laws l nd full odd) (n-2)
  dsimp only at h
  rw [←b,h x y,a1,a2,a3]
  simp [evalT,hit]

end WalkTotals
end
