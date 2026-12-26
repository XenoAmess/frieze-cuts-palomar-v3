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
-- Directed
open Lean.Grind Cuts Strata Sieve Farey Delete
open scoped Classical
namespace Directed
variable {R : Type} [Field R]
def basis (v : Frame R) (t : R) : Mat R :=
  ⟨(stepV v t).x.1,(stepV v t).x.2,v.x.1,v.x.2⟩
def table (l : List R) (X : List (Frame R)) :=
  (cart X l).map fun z => basis z.1 z.2
theorem oriented_table (l : List R) (X : List (Frame R)) :
    ∀ P ∈ table l X, oriented P := by
  intro P m
  obtain ⟨⟨v,t⟩,_,rfl⟩ := List.mem_map.mp m
  exact Farey.turn v t
noncomputable def weight (v w : Frame R) (P : Mat R) :=
  hit (decide (same v.x (bot P))) * hit (decide (same (top P) w.x))
theorem directed (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (X : List (Frame R)) (hx : transversal X) (v w : Frame R) :
    total (table l X) (weight v w) = hit (edge v w) := by
  have h (z : Frame R) :
      total l (fun t => weight v w (basis z t)) = hit (edge v w) * hit (v == z) := by
    change total l (fun t => hit (v == z) * hit (stepV z t == w)) = _
    rw [scale,← mapped l z (fun a => hit (a == w)),Farey.single l nd full z w,Int.mul_comm]
    by_cases e : same v.x z.x
    · exact congrArg (fun a => a*hit (v == z)) (adj_inv w v z e).symm
    · change _*hit (decide (same v.x z.x)) = _*hit (decide (same v.x z.x))
      simp [hit,e]
  have ht : total (table l X) (weight v w) = total X (fun z =>
      total l (fun t => weight v w (basis z t))) := by
    unfold table cart
    simp only [total,List.map_map,Function.comp_def]
    have g := Mobius.flat_total X (fun z => l.map (fun t => (z,t)))
      (fun p => weight v w (basis p.1 p.2))
    simpa only [total,List.map_map,Function.comp_def] using g
  rw [ht]
  simp only [h,scale,hx v,Int.mul_one]
theorem cardinality (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R) ≠ 0) (X : List (Frame R)) (hx : transversal X) :
    2*((table l X).length : Int) = l.length*((l.length : Int)^2-1) := by
  let w : Frame R := ⟨(1,0),(0,1),by simp only [cross];grind⟩
  have h := (sizes l nd full odd X hx w).1
  simp only [table,List.length_map,cart_size,Int.natCast_mul]
  grind
theorem enumeration (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R) ≠ 0) :
    ∃ E : List (Mat R), (∀ P ∈ E, oriented P) ∧
      (∀ v w : Frame R, total E (weight v w) = hit (edge v w)) ∧
      2*(E.length : Int) = l.length*((l.length : Int)^2-1) := by
  obtain ⟨X,hx⟩ := transversal_exists _ full
  exact ⟨table l X,oriented_table _ _,directed l nd full X hx,cardinality l nd full odd X hx⟩
end Directed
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
def ordered (E : List (Mat (Fin p))) :=
  (∀ Q ∈ E, oriented Q) ∧ (∀ v w : Fin p × Fin p, v ≠ (0,0) → w ≠ (0,0) →
    total E (fun Q =>
      hit (decide (same v (bot Q))) * hit (decide (same (top Q) w))) =
      hit (decide (sign (cross v w)))) ∧
    2*(E.length : Int) = p*((p : Int)^2-1)
theorem edges (hp : prime p) (odd : p%2=1) : ∃ E : List (Mat (Fin p)), ordered E := by
  letI : Inv (Fin p) := ⟨inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨power hp⟩
  letI : Field (Fin p) := Field.mk (fun _ _ => rfl) (nontrivial hp)
    (show inv hp 0 = 0 by simp [inv]) (fun {a} e => cancel hp a e)
    (fun a => Semiring.pow_zero a) (fun a n => Semiring.pow_succ a n) (neg_power hp)
  have ne : (2 : Fin p) ≠ 0 := by
    intro e
    have t := congrArg Fin.val e
    change 2%p=0 at t
    have := hp.1
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  obtain ⟨E,he,k,b⟩ := Directed.enumeration _ (List.nodup_finRange p) List.mem_finRange ne
  rw [List.length_finRange] at b
  refine ⟨E,he,?_,b⟩
  intro v w nv nw
  obtain ⟨x,rfl⟩ := Farey.frame_exists _ nv
  obtain ⟨y,rfl⟩ := Farey.frame_exists _ nw
  exact k x y
open Anchors Labelled Diagonals
theorem normalized (hp : prime p) (odd : p%2=1) (n : Nat) (hn : 5≤n)
    (P : Mat (Fin 2)) (bp : oriented P) :
    ∃ E : List (Mat (Fin p)), ordered E ∧
      (E.length : Int)*(((solutions p n).filter rr).length : Int) =
        total (subsets (testList n)) (fun s =>
          (if s=[] then 0 else -alt s)*hom E n s) ∧
      (E.length : Int)*(((solutions (2*p) n).filter (oc p)).length : Int) =
        total (subsets (testList n)) (fun s =>
          -alt s*((solutions 2 n).length-fixed n s P)*hom E n s) := by
  obtain ⟨E,h⟩ := edges hp odd
  exact ⟨E,h,sieve odd n hn P bp E h.1⟩
end Residues
end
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
-- Rim
open Lean.Grind Cuts
namespace Rim
variable {R : Type} [Field R]
abbrev Point (R : Type) := R × R × R
abbrev Param (R : Type) := R × Point R
def fits (x y z : R) : Prop :=
  (x*y=0 ∨ x*y=2) ∧
  ((x-1)*(1+z)=0 ∨ (x-1)*(1+z)= -2) ∧
  (z*(1-y)=0 ∨ z*(1-y)= -2)
def clean (x y z : R) := x≠0 ∧ x≠1 ∧ y≠0 ∧ y≠1 ∧ z≠0 ∧ z≠ -1
def branch (x : R) : Point R := (x,2*x⁻¹,(1+x)*(1-x)⁻¹)
theorem forced (x y z : R) (a : fits x y z) (b : clean x y z) :
    x*y=2 ∧ (1-x)*z=1+x ∧ z*(1-y)= -2 := by
  have g : (x-1)*(1+z) ≠ 0 := by unfold clean at b;grind
  unfold fits at a
  unfold clean at b
  grind
theorem determinant (x y z : R) (a : x*y=2) (b : (1-x)*z=1+x) :
    x*(1-x)*(1+z-y*z)= -2 := by
  have c : x*(1-x)*(1+z-y*z)=x*(1-x)+x*((1-x)*z)-(x*y)*((1-x)*z) := by grind
  rw [c,a,b]
  grind
theorem recover (x y z : R) (odd : (2:R) ≠ 0) (a : fits x y z) (b : clean x y z) :
    x*x-x+2=0 ∧ branch x=(x,y,z) := by
  obtain ⟨xy,xz,yz⟩ := forced x y z a b
  have det := determinant x y z xy xz
  obtain ⟨x0,x1,_⟩ := b
  have u := Field.mul_inv_cancel x0
  have v := Field.mul_inv_cancel (show 1-x ≠0 by grind)
  have j : 1+z-y*z= -1 := by grind
  rw [j] at det
  simp only [branch,Prod.mk.injEq]
  grind
theorem extend (x : R) (odd : (2:R) ≠ 0) (q : x*x-x+2=0) :
    let y := 2*x⁻¹
    let z := (1+x)*(1-x)⁻¹
    fits x y z ∧ clean x y z := by
  let y := 2*x⁻¹
  let z := (1+x)*(1-x)⁻¹
  have r : x*(1-x)=2 := by grind
  have ⟨_,n,m⟩ := (Roots.prism_test x odd).mpr q
  have x0 : x ≠ 0 := by grind
  have x1 : 1-x ≠ 0 := by grind
  have u := Field.mul_inv_cancel x0
  have v := Field.mul_inv_cancel x1
  have a : x*y=2 := by unfold y;grind
  have b : (1-x)*z=1+x := by unfold z;grind
  have det := determinant x y z a b
  rw [r] at det
  have c : z*(1-y)= -2 := by
    have f : 2*(2+z*(1-y))=0 := by grind
    grind
  change fits x y z ∧ clean x y z
  unfold fits clean
  grind
def collapsed (R : Type) [Field R] : List (Point R) :=
  [(0,1,-1),(0,-1,-1),(0,1,1),(0,3,1),
   (1,0,0),(1,0,-2),(1,2,0),(1,2,2),
   (-1,0,0),(3,0,-2),(2,1,-1),(-2,-1,-1),(-1,-2,0),(2,1,-3)]
theorem bad (x y z : R) (odd : (2:R)≠0) :
    (x,y,z) ∈ collapsed R ↔ fits x y z ∧ ¬clean x y z := by
  have inv2 := Field.mul_inv_cancel odd
  have n : (1:R) ≠ -1 := by grind
  constructor
  · simp only [collapsed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    unfold fits clean
    grind
  · rintro ⟨h,k⟩
    unfold fits at h
    unfold clean at k
    have f : x ≠ 0 → y ≠ 0 → x*y=2 := by grind
    have g : x ≠ 1 → z ≠ -1 → (1-x)*z=1+x := by grind
    have v : z ≠ 0 → y ≠ 1 → z*(1-y)= -2 := by grind
    have aux : ∀ a b : R, 2*a=2*b → a=b := by intro a b e;grind
    simp only [collapsed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    by_cases h0 : x=0
    · grind
    by_cases h1 : x=1
    · grind
    by_cases h2 : y=0
    · grind
    have xy := f h0 h2
    by_cases h3 : z= -1
    · grind
    have xz := g h1 h3
    grind
theorem distinct (odd : (2:R)≠0) (three : (3:R)≠0) : (collapsed R).Nodup := by
  have n : (4:R) ≠ 0 := by
    rw [show (4:R)=2*2 by grind]
    have aux (x : R) (e : x≠0) : x*x≠0 := by intro eq;grind
    exact aux _ odd
  simp only [collapsed,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,Prod.mk.injEq]
  grind
end Rim
end
section
-- Placements
open Lean.Grind Strata Rim
open scoped Classical
namespace Placements
variable {R : Type} [Field R] [DecidableEq R]
def roots (l : List R) := (l.filter (fun x => decide (x*x-x+2=0))).map branch
theorem nodup (l : List R) (nd : l.Nodup) : (roots l).Nodup := by
  exact nodup_map _ _ (nd.filter _) (fun a _ b _ e => congrArg Prod.fst e)
theorem spec (l : List R) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) (x y z : R) :
    (x,y,z) ∈ roots l ↔ fits x y z ∧ clean x y z := by
  constructor
  · intro e
    obtain ⟨v,h,k⟩ := List.mem_map.mp e
    have q := _root_.of_decide_eq_true (List.mem_filter.mp h).2
    have r := extend v odd q
    change fits (branch v).1 (branch v).2.1 (branch v).2.2 ∧
           clean (branch v).1 (branch v).2.1 (branch v).2.2 at r
    rw [k] at r
    exact r
  · rintro ⟨a,b⟩
    obtain ⟨h,k⟩ := Rim.recover x y z odd a b
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨full x,decide_eq_true h⟩,k⟩
def doubled (l : List (Point R)) : List (Param R) :=
  l.map (fun a => (1,a)) ++ l.map (fun a => (-1,a))
omit [DecidableEq R] in
theorem double_mem (l : List (Point R)) (t x y z : R) :
    (t,x,y,z) ∈ doubled l ↔ Cuts.sign t ∧ (x,y,z) ∈ l := by
  simp [doubled,Cuts.sign];grind
omit [DecidableEq R] in
theorem double_nd (l : List (Point R)) (nd : l.Nodup) (odd : (2:R)≠0) :
    (doubled l).Nodup := by
  have h (t : R) := nodup_map (fun a => (t,a)) l nd (by simp)
  rw [doubled,List.nodup_append]
  refine ⟨h _, h _,?_⟩
  rintro _ a _ b rfl
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,_,k⟩ := List.mem_map.mp b
  have := congrArg Prod.fst k
  have d : (-1:R)=1 := this
  grind
theorem enumeration (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) :
    let r := doubled (roots l)
    r.Nodup ∧ (∀ t x y z, (t,x,y,z) ∈ r ↔ Cuts.sign t ∧ fits x y z ∧ clean x y z) ∧
      (r.length:Int)=2+2*Roots.chi (-7:R) := by
  refine ⟨double_nd _ (nodup l nd) odd,fun t x y z => ?_,?_⟩
  · rw [double_mem,spec l full odd]
  · have e := Roots.prism l nd full odd
    simp only [doubled,roots,List.length_append,List.length_map]
    omega
theorem all_maps (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R)≠0) (three : (3:R)≠0) :
    let r := doubled (roots l ++ collapsed R)
    r.Nodup ∧ (∀ t x y z, (t,x,y,z) ∈ r ↔ Cuts.sign t ∧ fits x y z) ∧
      (r.length:Int)=30+2*Roots.chi (-7:R) := by
  have h : (roots l ++ collapsed R).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup l nd,distinct odd three,?_⟩
    rintro ⟨x,y,z⟩ a _ b rfl
    exact ((bad _ _ _ odd).mp b).2 ((spec l full odd _ _ _).mp a).2
  refine ⟨double_nd _ h odd,fun t x y z => ?_,?_⟩
  · rw [double_mem,List.mem_append,spec l full odd,bad _ _ _ odd]
    grind
  · have e := Roots.prism l nd full odd
    have c : (collapsed R).length=14 := rfl
    simp only [doubled,roots,List.length_append,List.length_map,c]
    omega
end Placements
end
section
-- Prism
open Lean.Grind Cuts Rim
namespace Prism
variable {R : Type} [Field R]
abbrev Vec (R : Type) := R × R
abbrev Quad (R : Type) := Vec R × Vec R × Vec R × Vec R
def base (R : Type) [Field R] : Mat R := ⟨0,1,1,0⟩
theorem base_ok : oriented (base R) := by simp only [base,oriented,top,bot,cross];grind
def links (P : Mat R) (q : Quad R) : Prop :=
  let (a,b,c,d) := q
  sign (cross (bot P) a) ∧ sign (cross (top P) a) ∧
  sign (cross (bot P) b) ∧ sign (cross (top P) c) ∧
  sign (cross a d) ∧ sign (cross b c) ∧ sign (cross b d) ∧ sign (cross c d)
def apart (P : Mat R) (q : Quad R) : Prop :=
  let (a,b,c,d) := q
  ¬same c (bot P) ∧ ¬same d (bot P) ∧ ¬same b (top P) ∧
  ¬same d (top P) ∧ ¬same a b ∧ ¬same a c
def rel (q r : Quad R) :=
  same q.1 r.1 ∧ same q.2.1 r.2.1 ∧ same q.2.2.1 r.2.2.1 ∧ same q.2.2.2 r.2.2.2
def draw (r : Param R) : Quad R :=
  let (t,x,y,z) := r
  ((1,t),(t*x,1),(1,t*y),(t*z,1+z))
theorem sym (a b : Vec R) (h : same a b) : same b a := by
  cases a;cases b
  simp only [same,Cuts.flip,Prod.mk.injEq] at *
  grind
theorem trans (a b c : Vec R) (j : same a b) (k : same b c) : same a c := by
  cases a;cases b;cases c
  simp only [same,Cuts.flip,Prod.mk.injEq] at *
  grind
theorem joint (a b c d : Vec R) (h : same a b) (k : same c d) :
    same a c ↔ same b d :=
  ⟨fun j => trans _ _ _ (trans _ _ _ (sym _ _ h) j) k,
   fun j => trans _ _ _ (trans _ _ _ h j) (sym _ _ k)⟩
theorem rev (a b : Vec R) : sign (cross a b) ↔ sign (cross b a) := by
  simp only [cross,sign];grind
theorem edges (a b c d : Vec R) (h : same a b) (k : same c d) :
    sign (cross a c) ↔ sign (cross b d) := by
  rw [signed_edge _ _ _ h,rev b c,signed_edge _ _ _ k,rev]
theorem transfer (P : Mat R) (q r : Quad R) (e : rel q r) :
    links P q ↔ links P r := by
  rcases q with ⟨a,b,c,d⟩
  rcases r with ⟨u,v,w,z⟩
  obtain ⟨i,j,k,l⟩ := e
  exact and_congr (edges _ _ _ _ (.inl rfl) i) (and_congr (edges _ _ _ _ (.inl rfl) i)
    (and_congr (edges _ _ _ _ (.inl rfl) j) (and_congr (edges _ _ _ _ (.inl rfl) k)
    (and_congr (edges _ _ _ _ i l) (and_congr (edges _ _ _ _ j k)
    (and_congr (edges _ _ _ _ j l) (edges _ _ _ _ k l)))))))
theorem separate (P : Mat R) (q r : Quad R) (e : rel q r) :
    apart P q ↔ apart P r := by
  rcases q with ⟨a,b,c,d⟩
  rcases r with ⟨u,v,w,z⟩
  obtain ⟨i,j,k,l⟩ := e
  exact and_congr (not_congr (joint _ _ _ _ k (.inl rfl))) (and_congr (not_congr (joint _ _ _ _ l (.inl rfl)))
    (and_congr (not_congr (joint _ _ _ _ j (.inl rfl))) (and_congr (not_congr (joint _ _ _ _ l (.inl rfl)))
    (and_congr (not_congr (joint _ _ _ _ i j)) (not_congr (joint _ _ _ _ i k))))))
theorem test (t x y z : R) (h : sign t) :
    links (base R) (draw (t,x,y,z)) ↔ fits x y z := by
  simp only [links,base,draw,top,bot,cross,sign,fits] at *
  rcases h with rfl|rfl <;> grind
theorem no_repeat (t x y z : R) (h : sign t) :
    apart (base R) (draw (t,x,y,z)) ↔ clean x y z := by
  simp only [apart,base,draw,top,bot,clean,same,Cuts.flip,Prod.mk.injEq]
  rcases h with rfl|rfl <;> grind
theorem unique (t x y z u v w r : R) (h : sign t) (k : sign u) (odd : (2:R)≠0)
    (e : rel (draw (t,x,y,z)) (draw (u,v,w,r))) :
    (t,x,y,z)=(u,v,w,r) := by
  simp only [rel,draw,same,Cuts.flip,Prod.mk.injEq] at e
  simp only [Prod.mk.injEq]
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> grind
theorem unit_side (a b : R) (h : sign a) : ∃ w : R, same (a,b) (1,w) := by
  rcases h with rfl|rfl
  · exact ⟨b,.inl rfl⟩
  · exact ⟨-b,.inr (by simp only [Cuts.flip,Prod.mk.injEq];grind)⟩
theorem end_side (t a b : R) (h : sign t) (k : sign (cross (1,t) (a,b))) :
    ∃ z, same (a,b) (t*z,1+z) := by
  simp only [sign,cross] at k
  rcases k with l|l
  · refine ⟨t*a,.inl ?_⟩
    simp only [Prod.mk.injEq]
    rcases h with rfl|rfl <;> grind
  · refine ⟨-(t*a),.inr ?_⟩
    simp only [Cuts.flip,Prod.mk.injEq]
    rcases h with rfl|rfl <;> grind
theorem parametrise (q : Quad R) (e : links (base R) q) :
    ∃ t x y z, sign t ∧ fits x y z ∧ rel q (draw (t,x,y,z)) := by
  rcases q with ⟨⟨a,b⟩,⟨c,d⟩,⟨u,v⟩,⟨i,j⟩⟩
  have ⟨ab,ba,cd,uv,ij,_⟩ := e
  simp only [base,cross,bot,top,sign] at ab ba cd uv
  obtain ⟨t,h⟩ := unit_side a b (by unfold sign;grind)
  have ht : sign t := by
    simp only [same,Cuts.flip,Prod.mk.injEq] at h
    unfold sign;grind
  obtain ⟨w,r⟩ := unit_side d c (by unfold sign;grind)
  obtain ⟨s,k⟩ := unit_side u v (by unfold sign;grind)
  obtain ⟨z,l⟩ := end_side t i j ht ((signed_edge _ _ _ h).mp ij)
  have m : rel ((a,b),(c,d),(u,v),(i,j)) (draw (t,t*w,t*s,z)) := by
    refine ⟨h,?_,?_,l⟩
    · simp only [draw,same,Cuts.flip,Prod.mk.injEq] at r ⊢
      rcases ht with rfl|rfl <;> grind
    · simp only [draw,same,Cuts.flip,Prod.mk.injEq] at k ⊢
      rcases ht with rfl|rfl <;> grind
  exact ⟨t,t*w,t*s,z,ht,(test _ _ _ _ ht).mp ((transfer _ _ _ m).mp e),m⟩
theorem rel_sym (a b : Quad R) (e : rel a b) : rel b a :=
  ⟨sym _ _ e.1,sym _ _ e.2.1,sym _ _ e.2.2.1,sym _ _ e.2.2.2⟩
theorem rel_trans (a b c : Quad R) (h : rel a b) (k : rel b c) : rel a c :=
  ⟨trans _ _ _ h.1 k.1,trans _ _ _ h.2.1 k.2.1,trans _ _ _ h.2.2.1 k.2.2.1,
    trans _ _ _ h.2.2.2 k.2.2.2⟩
theorem adjacent (a b : Vec R) (e : sign (cross a b)) : ¬same a b := by
  intro h
  have g := (signed_edge _ _ _ h).mp e
  simp only [cross,sign] at g
  grind
end Prism
end
section
-- Bases
open Lean.Grind Cuts Rim Prism Placements
namespace Bases
variable {R : Type} [Field R]
def plane (P : Mat R) (v : Vec R) : Vec R :=
  (P.c*v.1+P.a*v.2,P.d*v.1+P.b*v.2)
def coords (P : Mat R) (v : Vec R) : Vec R := (cross v (top P),cross (bot P) v)
def liftQ (f : Vec R → Vec R) (q : Quad R) : Quad R :=
  (f q.1,f q.2.1,f q.2.2.1,f q.2.2.2)
theorem inverse (P : Mat R) (h : oriented P) (v : Vec R) :
    plane P (coords P v)=v ∧ coords P (plane P v)=v := by
  cases v
  simp only [oriented,plane,coords,bot,top,cross,Prod.mk.injEq] at *
  grind
theorem det (P : Mat R) (h : oriented P) (v w : Vec R) :
    cross (plane P v) (plane P w) = cross v w := by
  have e : cross (plane P v) (plane P w) = cross (bot P) (top P) * cross v w := by
    simp only [cross,plane,bot,top];grind
  rw [e,h];grind
theorem classes (P : Mat R) (h : oriented P) (v w : Vec R) :
    same (plane P v) (plane P w) ↔ same v w := by
  have g (z : Vec R) : Cuts.flip (plane P z)=plane P (Cuts.flip z) := by
    simp only [plane,Cuts.flip,Prod.mk.injEq];grind
  have i (a b : Vec R) : plane P a=plane P b ↔ a=b := by
    refine ⟨fun e => ?_,congrArg _⟩
    simpa only [(inverse P h _).2] using congrArg (coords P) e
  rw [same,same,g,i,i]
theorem equivalent (P : Mat R) (h : oriented P) (q r : Quad R) :
    rel (liftQ (plane P) q) (liftQ (plane P) r) ↔ rel q r := by
  simp only [rel,liftQ,classes P h]
theorem change_basis (P : Mat R) (h : oriented P) (q : Quad R) :
    (links P (liftQ (plane P) q) ↔ links (base R) q) ∧
    (apart P (liftQ (plane P) q) ↔ apart (base R) q) := by
  have a : bot P=plane P (bot (base R)) := by
    simp only [base,bot,plane,Prod.mk.injEq];grind
  have b : top P=plane P (top (base R)) := by
    simp only [base,top,plane,Prod.mk.injEq];grind
  simp only [links,apart,liftQ,a,b,det P h,classes P h,and_self]
theorem prism_drawing (P : Mat R) (h : oriented P) (q : Quad R) :
    links P q ∧ apart P q ↔
    ∃ t x y z, sign t ∧ fits x y z ∧ clean x y z ∧ rel q (liftQ (plane P) (draw (t,x,y,z))) := by
  constructor
  · rintro ⟨e,j⟩
    let u := liftQ (coords P) q
    have orig : liftQ (plane P) u=q := by simp only [u,liftQ,(inverse P h _).1]
    have m := change_basis P h u
    rw [orig] at m
    obtain ⟨t,x,y,z,ht,f,r⟩ := parametrise u (m.1.mp e)
    refine ⟨t,x,y,z,ht,f,(no_repeat _ _ _ _ ht).mp ((separate _ _ _ r).mp (m.2.mp j)),?_⟩
    exact orig ▸ (equivalent P h _ _).mpr r
  · rintro ⟨t,x,y,z,ht,f,k,r⟩
    have m := change_basis P h (draw (t,x,y,z))
    exact ⟨(transfer _ _ _ r).mpr (m.1.mpr ((test _ _ _ _ ht).mpr f)),
      (separate _ _ _ r).mpr (m.2.mpr ((no_repeat _ _ _ _ ht).mpr k))⟩
def represents (P : Mat R) (r : Param R) : Quad R := liftQ (plane P) (draw r)
def counts (P : Mat R) (n : Int) :=
  ∃ l : List (Param R), l.Nodup ∧ (l.length:Int)=n ∧
    (∀ q, links P q ∧ apart P q ↔ ∃ r ∈ l, rel q (represents P r)) ∧
    ∀ a ∈ l, ∀ b ∈ l, rel (represents P a) (represents P b) → a=b
theorem injective_count [DecidableEq R] (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (odd : (2:R)≠0) (P : Mat R) (h : oriented P) : counts P (2+2*Roots.chi (-7:R)) := by
  obtain ⟨n,m,k⟩ := enumeration l nd full odd
  refine ⟨_,n,k,?_,?_⟩
  · intro q
    rw [prism_drawing P h]
    constructor
    · rintro ⟨t,x,y,z,a,b,c,r⟩
      exact ⟨_,(m t x y z).mpr ⟨a,b,c⟩,r⟩
    · rintro ⟨⟨t,x,y,z⟩,mem,r⟩
      obtain ⟨a,b,c⟩ := (m t x y z).mp mem
      exact ⟨t,x,y,z,a,b,c,r⟩
  · rintro ⟨t,x,y,z⟩ a ⟨u,v,w,j⟩ b e
    exact Prism.unique _ _ _ _ _ _ _ _ ((m _ _ _ _).mp a).1 ((m _ _ _ _).mp b).1 odd
      ((equivalent P h _ _).mp e)
end Bases
end
section
-- Embeddings
open Lean.Grind Cuts Sieve Labelled
open scoped Classical
namespace Embeddings
abbrev Graph := List (Nat × Nat)
abbrev V (R : Type) := R × R
abbrev MapV (R : Type) := Nat → V R
variable {R : Type} [CommRing R]
def edge (u v : V R) := sign (cross u v)
def satisfies (g : Graph) (x : MapV R) := ∀ e ∈ g, edge (x e.1) (x e.2)
def alike (n : Nat) (x y : MapV R) := ∀ i<n, same (x i) (y i)
theorem symm (u v : V R) (h : same u v) : same v u := by
  cases u;cases v
  simp only [same,Cuts.flip,Prod.mk.injEq] at *
  grind
theorem compose (u v w : V R) (h : same u v) (e : same v w) : same u w := by
  cases u;cases v;cases w
  simp only [same,Cuts.flip,Prod.mk.injEq] at *
  grind
theorem swap_edge (u v : V R) : edge u v ↔ edge v u := by
  simp only [edge,cross,sign];grind
theorem keep (u v a b : V R) (h : same u a) (k : same v b) :
    edge u v ↔ edge a b := by
  rw [edge,edge,signed_edge _ _ _ h]
  change edge a v ↔ edge a b
  rw [swap_edge a v,swap_edge a b]
  exact signed_edge _ _ _ k
def cycle (n : Nat) : Graph :=
  (0,n-1)::(List.range (n-1)).map (fun i => (i,i+1))
theorem border (n : Nat) (x : MapV R) :
    satisfies (cycle n) x ↔ edge (x 0) (x (n-1)) ∧ ∀ i, i+1<n → edge (x i) (x (i+1)) := by
  simp [satisfies,cycle]
  grind
def live (n : Nat) (x : MapV R) := ∀ i<n, x i≠(0,0)
def index (n : Nat) (g : Graph) (L : List (MapV R)) :=
  (∀ x ∈ L, live n x ∧ satisfies g x) ∧
  ∀ y, live n y ∧ satisfies g y → total L (fun x => hit (decide (alike n x y)))=1
def realizes (R : Type) [CommRing R] (n : Nat) (g : Graph) (m : Int) :=
  ∃ L : List (MapV R), index n g L ∧ (L.length:Int)=m
theorem canonical (n : Nat) (g : Graph) (a b : Int)
    (ha : realizes R n g a) (hb : realizes R n g b) : a=b := by
  obtain ⟨A,⟨u,v⟩,rfl⟩ := ha
  obtain ⟨B,⟨s,t⟩,rfl⟩ := hb
  let f (x y : MapV R) := hit (decide (alike n y x))
  have e : total A (fun x => total B (f x)) = total A (fun _ => 1) :=
    eq_total _ _ _ fun x m => t _ (u x m)
  have d : total B (fun y => total A (fun x => f x y)) = total B (fun _ => 1) := by
    apply eq_total
    intro y m
    rw [← v _ (s y m)]
    apply eq_total
    intro x _
    have r : alike n x y ↔ alike n y x :=
      ⟨fun h i a => symm _ _ (h i a),fun h i a => symm _ _ (h i a)⟩
    simp only [f,r]
  rw [swap] at e
  rw [d,Farey.entries,Farey.entries] at e
  omega
noncomputable def H (R : Type) [CommRing R] (n : Nat) (g : Graph) : Int :=
  if h : ∃ m, realizes R n g m then Classical.choose h else 0
theorem evaluate (n : Nat) (g : Graph) (m : Int) (r : realizes R n g m) : H R n g=m := by
  have h : ∃ k, realizes R n g k := ⟨_,r⟩
  rw [H,dite_eq_left h]
  exact canonical n g _ m (Classical.choose_spec h) r
end Embeddings
end
section
-- WalkIndex
open Lean.Grind Cuts Embeddings Anchors
namespace WalkIndex
variable {R : Type} [CommRing R]
def pos (P : Mat R) (z : List (V R)) (i : Nat) : V R :=
  ((bot P::top P::z)[i]?).getD (0,0)
theorem step_pos (P : Mat R) (u : V R) (z : List (V R)) (i : Nat) :
    pos P (u::z) (i+1) = pos (appendV P u) z i := rfl
theorem reading (P : Mat R) (z : List (V R)) (i : Nat) (h : i≤z.length) :
    bot (lastFrame P (z.take i))=pos P z i ∧
    top (lastFrame P (z.take i))=pos P z (i+1) := by
  induction i generalizing P z with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases z with
    | nil => simp at h
    | cons u z =>
      rw [List.take_succ_cons,lastFrame,step_pos,step_pos P]
      exact ih _ _ (by simp at h;omega)
theorem walk_edges (P : Mat R) (z : List (V R)) :
    walks P z ↔ ∀ i, 0<i → i≤z.length → edge (pos P z i) (pos P z (i+1)) := by
  induction z generalizing P with
  | nil => simp [walks];grind
  | cons u z ih =>
    rw [walks,ih,List.length_cons]
    constructor
    · rintro ⟨a,b⟩ i h k
      by_cases e : i=1
      · subst i; exact a
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
        rw [step_pos,step_pos P]
        exact b j (by omega) (by omega)
    · intro h
      exact ⟨h 1 (by omega) (by omega),fun i a b => h (i+1) (by omega) (by omega)⟩
theorem closed_ends (P : Mat R) (z : List (V R)) (n : Nat) (l : z.length=n) :
    closed P z ↔ walks P z ∧ same (pos P z n) (bot P) ∧ same (pos P z (n+1)) (top P) := by
  have e := reading P z n (by omega)
  rw [List.take_of_length_le (by omega)] at e
  rw [closed,agrees,e.1,e.2,and_comm (a:=same (pos P z (n+1)) (top P))]
theorem cycle_ok (P : Mat R) (h : oriented P) (z : List (V R)) (c : closed P z)
    (n : Nat) (l : z.length=n) (hn : 3≤n) : satisfies (cycle n) (pos P z) := by
  obtain ⟨w,u,_⟩ := (closed_ends _ _ _ l).mp c
  rw [border]
  constructor
  · have e := (walk_edges _ _).mp w (n-1) (by omega) (by omega)
    rw [show n-1+1=n by omega,swap_edge] at e
    exact (signed_edge _ _ _ u).mp e
  · intro i a
    by_cases b : i=0
    · subst i; exact .inl h
    exact (walk_edges _ _).mp w i (by omega) (by omega)
theorem chord (P : Mat R) (z : List (V R)) (w : List R) (n : Nat) (l : z.length=n)
    (len : w.length=n) (h : oriented P) (f : follows P (shift w) z)
    (i j : Nat) (a : Frieze.diagonal n i j) :
    edge (pos P z i) (pos P z j) ↔ Arcs.flag w (i,j) = true := by
  have e := labelled P h w z f i j (by rw [len];exact a)
  unfold Frieze.diagonal at a
  unfold edgeAt at e
  simp only [(reading P z i (by omega)).1,(reading P z (j-1) (by omega)).2,
    show j-1+1=j by omega] at e
  exact e
theorem chord_list (P : Mat R) (z : List (V R)) (w : List R) (n : Nat) (l : z.length=n)
    (len : w.length=n) (h : oriented P) (f : follows P (shift w) z)
    (s : Graph) (a : admissible n s) :
    satisfies s (pos P z) ↔ s.all (Arcs.flag w) := by
  rw [List.all_eq_true]
  exact forall_congr' fun d => forall_congr' fun hd =>
    chord P z w n l len h f d.1 d.2 (a d hd)
theorem append_ok (g s : Graph) (x : MapV R) :
    satisfies (g++s) x ↔ satisfies g x ∧ satisfies s x := by
  simp [satisfies];grind
theorem bounded (n : Nat) (s : Graph) (a : admissible n s) (d : Nat × Nat)
    (h : d ∈ s) : d.1<n ∧ d.2<n := by
  have u := a d h
  unfold Frieze.diagonal at u
  omega
theorem copy (n : Nat) (s : Graph) (a : admissible n s) (x y : MapV R)
    (h : alike n x y) (g : satisfies s x) : satisfies s y := by
  intro d hd
  have ⟨i,j⟩ := bounded n s a _ hd
  exact (keep _ _ _ _ (h _ i) (h _ j)).mp (g _ hd)
theorem equiv_iff (z w : List (V R)) (h : z.length=w.length) :
    Cuts.equiv z w ↔ ∀ i<z.length, same (z[i]?.getD (0,0)) (w[i]?.getD (0,0)) := by
  induction z generalizing w with
  | nil => cases w <;> simp_all [Cuts.equiv]
  | cons u z ih =>
    cases w with
    | nil => simp at h
    | cons v w =>
      rw [Cuts.equiv,ih w (by simpa using h)]
      constructor
      · rintro ⟨a,b⟩ (_|i) hi
        · exact a
        · exact b i (by simpa using hi)
      · intro a
        exact ⟨a 0 (by simp),fun i h => a (i+1) (by simpa using h)⟩
theorem matching (P : Mat R) (z w : List (V R)) (n : Nat) (lz : z.length=n)
    (lw : w.length=n) (cz : closed P z) (cw : closed P w) :
    Cuts.equiv z w ↔ alike n (pos P z) (pos P w) := by
  rw [equiv_iff _ _ (by omega)]
  obtain ⟨_,a,b⟩ := (closed_ends _ _ n lz).mp cz
  obtain ⟨_,c,d⟩ := (closed_ends _ _ n lw).mp cw
  constructor
  · rintro e (_|(_|i)) hi
    · exact .inl rfl
    · exact .inl rfl
    · exact e i (by omega)
  · intro e i hi
    change same (pos P z (i+2)) (pos P w (i+2))
    by_cases p : i+2<n
    · exact e _ p
    by_cases q : i+2=n
    · rw [q]
      exact compose _ _ _ a (symm _ _ c)
    rw [show i+2=n+1 by omega]
    exact compose _ _ _ b (symm _ _ d)
end WalkIndex
end
section
-- WalkCover
open Lean.Grind Cuts Embeddings Anchors WalkIndex
namespace WalkCover
variable {R : Type} [CommRing R]
def start (P : Mat R) (x : MapV R) := same (x 0) (bot P) ∧ same (top P) (x 1)
def extend (n : Nat) (x : MapV R) (i : Nat) := if i<n then x i else x (i-n)
def tour (n : Nat) (x : MapV R) :=
  (List.range n).map fun j => extend n x (j+2)
omit [CommRing R] in
theorem tour_length (n : Nat) (x : MapV R) : (tour n x).length=n := by simp [tour]
theorem place (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R) (m : start P x)
    (i : Nat) (a : i<n+2) : same (pos P (tour n x) i) (extend n x i) := by
  match i with
  | 0 => rw [extend,ite_eq_left (by omega)];exact symm _ _ m.1
  | 1 => rw [extend,ite_eq_left (by omega)];exact m.2
  | j+2 =>
    change same ((tour n x)[j]?.getD (0,0)) _
    have l : j < (tour n x).length := by rw [tour_length];omega
    rw [List.getElem?_eq_getElem l]
    simp only [tour,List.getElem_map,List.getElem_range,Option.getD_some]
    exact .inl rfl
theorem inside (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R) (m : start P x) :
    alike n (pos P (tour n x)) x := by
  intro i h
  have e := place P n hn x m i (by omega)
  rwa [extend,ite_eq_left h] at e
theorem closed_tour (P : Mat R) (n : Nat) (hn : 3≤n) (x : MapV R)
    (m : start P x) (g : satisfies (cycle n) x) : closed P (tour n x) := by
  have one := place P n hn x m
  have l := tour_length n x
  have b := (border n x).mp g
  rw [closed_ends _ _ n l,walk_edges]
  refine ⟨?_,?_,?_⟩
  · intro i _ hi
    apply (keep _ _ _ _ (one i (by omega)) (one (i+1) (by omega))).mpr
    by_cases r : i+1<n
    · rw [extend,extend,ite_eq_left (by omega),ite_eq_left r]
      exact b.2 _ r
    by_cases e : i=n
    · subst i
      simp only [extend,ite_eq_right (by omega : ¬n<n),ite_eq_right (by omega : ¬n+1<n),
        Nat.sub_self,show n+1-n=1 by omega]
      exact b.2 0 (by omega)
    rw [extend,extend,ite_eq_left (by omega),ite_eq_right r,show i+1-n=0 by omega,
      show i=n-1 by omega]
    exact (swap_edge _ _).mp b.1
  · have q := one n (by omega)
    rw [extend,ite_eq_right (by omega),Nat.sub_self] at q
    exact compose _ _ _ q m.1
  · have q := one (n+1) (by omega)
    rw [extend,ite_eq_right (by omega),show n+1-n=1 by omega] at q
    exact compose _ _ _ q (symm _ _ m.2)
theorem recover_word (P : Mat R) (h : oriented P) (n : Nat) (hn : 3≤n)
    (s : Graph) (a : admissible n s) (x : MapV R) (m : start P x)
    (g : satisfies (cycle n++s) x) :
    ∃ w, w.length=n ∧ solution w ∧ s.all (Arcs.flag w) ∧ alike n (pos P (route P w)) x ∧
      ∀ v, v.length=n → solution v → alike n (pos P (route P v)) x → v=w := by
  obtain ⟨u,k⟩ := (append_ok _ _ _).mp g
  have c := closed_tour P n hn x m u
  obtain ⟨w,hw,l,e,j⟩ := onto P h _ c
  have t := tour_length n x
  rw [t] at l
  have b := inside P n hn x m
  have y := (matching P _ _ n ((graph_walk _ h _ hw).2.trans l) t
    (graph_walk _ h _ hw).1 c).mp e
  have d : alike n (pos P (route P w)) x :=
    fun i f => compose _ _ _ (y i f) (b i f)
  refine ⟨w,l,hw,?_,d,?_⟩
  · exact (chord_list P _ w n ((graph_walk P h w hw).2.trans l) l h (itinerary P w) s a).mp
      (WalkIndex.copy n s a _ _ (fun i f => symm _ _ (d i f)) k)
  · intro v r hv av
    have f := graph_walk P h v hv
    exact j _ ((matching P _ _ n (f.2.trans r) t f.1 c).mpr fun i z =>
      compose _ _ _ (av i z) (symm _ _ (b i z)))
theorem nonzero (h : (0:R)≠1) (u v : V R) (e : edge u v) : u ≠ (0,0) := by
  intro k
  rw [k] at e
  have m : (0:R) ≠ -1 := by
    intro d
    apply h
    calc
      (0:R) = -(-1:R) := by rw [← d];grind
      _ = 1 := by grind
  have a : cross ((0:R),0) v=0 := by unfold cross;grind
  rw [edge,a] at e
  exact e.elim h m
theorem cycle_live (h : (0:R)≠1) (n : Nat) (hn : 3≤n) (x : MapV R)
    (g : satisfies (cycle n) x) : live n x := by
  obtain ⟨a,b⟩ := (border _ _).mp g
  intro i m
  by_cases l : i+1<n
  · exact nonzero h _ _ (b i l)
  rw [show i=n-1 by omega]
  exact nonzero h _ _ ((swap_edge _ _).mp a)
end WalkCover
end
section
-- GraphMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings Anchors WalkIndex WalkCover
open scoped Classical
namespace GraphMass
variable {p : Nat} [NeZero p]
abbrev A (p : Nat) := MapV (Fin p)
def frames (E : List (Mat (Fin p))) :=
  (∀ P ∈ E, oriented P) ∧
  ∀ u v : V (Fin p), u≠(0,0) → v≠(0,0) → edge u v →
    total E (fun P => hit (decide (same u (bot P))) * hit (decide (same (top P) v)))=1
noncomputable def sectionAt (P : Mat (Fin p)) (n : Nat) (s : Graph) :=
  ((solutions p n).filter (fun w => s.all (Arcs.flag w))).map (fun w => pos P (route P w))
theorem restrict (P : Mat (Fin p)) (h : oriented P)
    (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s)
    (x : A p) (m : x ∈ sectionAt P n s) :
    satisfies (cycle n++s) x := by
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,t⟩ := List.mem_filter.mp k
  obtain ⟨l,g⟩ := (sol_mem _ _ _).mp i
  obtain ⟨c,d⟩ := graph_walk P h _ g
  rw [append_ok]
  exact ⟨cycle_ok P h _ c n (d.trans l) hn,(chord_list P _ w n (d.trans l) l h (itinerary P w) s a).mpr t⟩
theorem mass_one (P : Mat (Fin p)) (h : oriented P) (n : Nat) (hn : 3≤n)
    (s : Graph) (a : admissible n s) (x : A p) (g : satisfies (cycle n++s) x) :
    total (sectionAt P n s) (fun y => hit (decide (alike n y x))) =
    hit (decide (same (x 0) (bot P))) * hit (decide (same (top P) (x 1))) := by
  let ws := (solutions p n).filter (fun w => s.all (Arcs.flag w))
  let q (w : List (Fin p)) := decide (alike n (pos P (route P w)) x)
  have eq : total (sectionAt P n s) (fun y => hit (decide (alike n y x))) =
      ((ws.filter q).length:Int) := by
    rw [mass]
    simp only [sectionAt,total,List.map_map,ws,q,Function.comp_def]
  rw [eq]
  by_cases m : start P x
  · obtain ⟨w,l,u,f,r,j⟩ := recover_word P h n hn s a x m g
    have e : ws.filter q=[w] := by
      have t : (ws.filter q).Nodup := ((sol_nd p n).filter _).filter _
      have z : (ws.filter q).Perm [w] := by
        apply (List.perm_ext_iff_of_nodup t (by simp)).mpr
        intro v
        simp only [ws,q,List.mem_filter,sol_mem,decide_eq_true_eq,List.mem_singleton]
        constructor
        · rintro ⟨⟨⟨b,c⟩,_⟩,d⟩
          exact j _ b c d
        · rintro rfl
          exact ⟨⟨⟨l,u⟩,f⟩,r⟩
      simpa using z
    rw [e]
    simp [hit,m.1,m.2]
  · have e : ws.filter q=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro w _ b
      have r := _root_.of_decide_eq_true b
      exact m ⟨symm _ _ (r 0 (by omega)),r 1 (by omega)⟩
    rw [e]
    by_cases b : same (x 0) (bot P)
    · have v : ¬same (top P) (x 1) := fun k => m ⟨b,k⟩
      simp [hit,v]
    · simp [hit,b]
theorem realize (nz : (0:Fin p)≠1) (E : List (Mat (Fin p))) (fe : frames E)
    (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) :
    realizes (Fin p) n (cycle n++s) ((E.length:Int)*allow p n s) := by
  let L := E.flatMap (fun P => sectionAt P n s)
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨P,i,j⟩ := List.mem_flatMap.mp m
    have k := restrict P (fe.1 P i) n hn s a x j
    exact ⟨cycle_live nz n hn x ((append_ok _ _ _).mp k).1,k⟩
  · rintro x ⟨l,g⟩
    have e := ((border _ _).mp ((append_ok _ _ _).mp g).1).2 0 (by omega)
    rw [Mobius.flat_total,← fe.2 (x 0) (x 1) (l 0 (by omega)) (l 1 (by omega)) e]
    apply eq_total
    exact fun P i => mass_one P (fe.1 _ i) n hn s a x g
  · have t := Mobius.flat_total E (fun P => sectionAt P n s) (fun _ => 1)
    simp only [Farey.entries,Int.mul_one,sectionAt,List.length_map] at t
    rw [allow,←mass]
    exact t
theorem index_odd (hp : Residues.prime p) (odd : p%2=1) :
    ∃ E : List (Mat (Fin p)), Residues.ordered E ∧ frames E := by
  obtain ⟨E,h⟩ := Residues.edges hp odd
  refine ⟨E,h,h.1,?_⟩
  intro u v nu nv e
  rw [h.2.1 u v nu nv]
  unfold edge at e
  simp [hit,e]
def binary : List (Mat (Fin 2)) :=
  [⟨0,1,1,0⟩,⟨1,0,0,1⟩,⟨1,1,1,0⟩,⟨1,0,1,1⟩,⟨1,1,0,1⟩,⟨0,1,1,1⟩]
theorem index_two : frames binary := by
  constructor
  · simp only [binary,List.forall_mem_cons,oriented];simp;decide +kernel
  · have f : ∀ a b c d : Fin 2, sign (cross (a,b) (c,d)) →
        total binary (fun P =>
          hit (decide ((a,b)=bot P ∨ (a,b)=Cuts.flip (bot P))) *
          hit (decide (top P=(c,d) ∨ top P=Cuts.flip (c,d))))=1 := by
      unfold sign;decide +kernel
    rintro ⟨a,b⟩ ⟨c,d⟩ _ _ e
    rw [← f a b c d e]
    apply eq_total
    intro P _
    unfold same
    have same_dec (u : Prop) (x y : Decidable u) : @decide u x = @decide u y :=
      congrArg (@decide u) (Subsingleton.elim x y)
    congr 2 <;> apply same_dec
theorem by_edges (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) :
    H (Fin 2) n (cycle n++s)=6*allow 2 n s := by
  exact evaluate _ _ _ (realize (by decide) binary index_two n hn _ a)
end GraphMass
end
section
-- Relabel
open Lean.Grind Embeddings Cuts Sieve
open scoped Classical
namespace Relabel
variable {R : Type} [CommRing R]
def permutes (n : Nat) (f g : Nat → Nat) :=
  ∀ i<n, f i<n ∧ g i<n ∧ f (g i)=i ∧ g (f i)=i
def within (n : Nat) (s : Graph) := ∀ d ∈ s, d.1<n ∧ d.2<n
def mark (f : Nat → Nat) (d : Nat × Nat) :=
  (min (f d.1) (f d.2),max (f d.1) (f d.2))
theorem image (s t : Graph) (f : Nat → Nat) (h : (s.map (mark f)).Perm t) (x : MapV R) :
    satisfies t x ↔ satisfies s (x ∘ f) := by
  unfold satisfies
  have u (i j : Nat) :
      edge (x (min i j)) (x (max i j)) ↔ edge (x i) (x j) := by
    by_cases k : i≤j
    · rw [Nat.min_eq_left k,Nat.max_eq_right k]
    · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),swap_edge]
  constructor
  · intro a d b
    exact (u _ _).mp (a _ (h.mem_iff.mp (List.mem_map.mpr ⟨d,b,rfl⟩)))
  · intro a d b
    obtain ⟨r,i,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr b)
    exact (u _ _).mpr (a r i)
theorem rename_index (n : Nat) (s t : Graph) (f g : Nat → Nat) (p : permutes n f g)
    (b : within n s) (e : (s.map (mark f)).Perm t) (L : List (MapV R)) (r : index n s L) :
    index n t (L.map (fun x => x ∘ g)) := by
  obtain ⟨a,c⟩ := r
  constructor
  · intro y h
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v⟩ := a _ i
    refine ⟨fun j k => u _ (p j k).2.1,(image s t f e _).mpr ?_⟩
    intro d l
    have q := b _ l
    simp only [Function.comp_apply,(p _ q.1).2.2.2,(p _ q.2).2.2.2]
    exact v _ l
  · rintro y ⟨i,j⟩
    have h := c (y ∘ f) ⟨fun k d => i _ (p k d).1,(image _ _ _ e _).mp j⟩
    rw [←h]
    unfold total
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    have eq : alike n (z ∘ g) y ↔ alike n z (y ∘ f) := by
      constructor
      · intro hx k d
        simpa only [Function.comp_apply,(p k d).2.2.2] using hx (f k) (p k d).1
      · intro hx k d
        simpa only [Function.comp_apply,(p k d).2.2.1] using hx (g k) (p k d).2.1
    simp only [Function.comp_apply,eq]
theorem rename (n : Nat) (s t : Graph) (f g : Nat → Nat) (p : permutes n f g)
    (b : within n s) (e : (s.map (mark f)).Perm t) (m : Int) (r : realizes R n s m) :
    realizes R n t m := by
  obtain ⟨L,a,rfl⟩ := r
  exact ⟨_,rename_index n s t f g p b e L a,by rw [List.length_map]⟩
theorem cycle_within (n : Nat) (hn : 3≤n) (s : Graph) (a : Anchors.admissible n s) :
    within n (cycle n++s) := by
  intro d m
  rcases List.mem_append.mp m with r|r
  · rcases List.mem_cons.mp r with rfl|h
    · simp;omega
    · obtain ⟨i,k,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp k
      simp;omega
  exact WalkIndex.bounded _ _ a _ r
def toIndex (l : List Nat) (i : Nat) := l[i]?.getD 0
def check (n : Nat) (s t : Graph) (l r : List Nat) :=
  (List.range n).all (fun i =>
    let f := toIndex l
    let g := toIndex r
    decide (f i<n ∧ g i<n ∧ f (g i)=i ∧ g (f i)=i)) &&
    decide (((cycle n++s).map (mark (toIndex l))).Perm t)
theorem transport (n : Nat) (hn : 3≤n) (s t : Graph) (l r : List Nat)
    (a : Anchors.admissible n s) (h : check n s t l r)
    (m : Int) (v : realizes R n (cycle n++s) m) : realizes R n t m := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h
  exact rename _ _ _ (toIndex l) (toIndex r) h.1 (cycle_within n hn s a) h.2 _ v
end Relabel
end
section
-- Wheel
open Lean.Grind Cuts Embeddings WalkCover
namespace Wheel
def spokes : Graph := [(0,2),(0,3),(0,4),(1,5)]
def wheel := cycle 6 ++ spokes
abbrev Four (R : Type) := R × R × R × R
variable {R : Type} [CommRing R]
def ray (P : Mat R) (x : R) : V R := (P.a+x*P.c,P.b+x*P.d)
def render (P : Mat R) (t : Four R) : MapV R
  | 0 => bot P
  | 1 => top P
  | 2 => ray P t.1
  | 3 => ray P t.2.1
  | 4 => ray P t.2.2.1
  | _ => ray P t.2.2.2
def accepts (t : Four R) :=
  let (a,b,c,d) := t
  sign a ∧ sign (b-a) ∧ sign (c-b) ∧ sign (d-c) ∧ sign d
def simple (t : Four R) := [(0:R),t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup
theorem initial (P : Mat R) : ray P 0=top P := by
  simp only [ray,top,Prod.mk.injEq];grind
theorem normal (P : Mat R) (h : oriented P) (x : R) : cross (bot P) (ray P x)=1 := by
  simp only [oriented,cross,bot,top,ray] at *
  grind
theorem difference (P : Mat R) (h : oriented P) (x y : R) :
    cross (ray P x) (ray P y) = x-y := by
  have e : cross (ray P x) (ray P y) = cross (bot P) (top P)*(x-y) := by
    simp only [cross,bot,top,ray];grind
  rw [e,h];grind
theorem represented (P : Mat R) (h : oriented P) (v : V R) (e : edge (bot P) v) :
    ∃ x, same v (ray P x) := by
  have rep (u : V R) (k : cross (bot P) u=1) : u=ray P (cross u (top P)) := by
    cases u
    simp only [oriented,cross,bot,top,ray,Prod.mk.injEq] at *
    grind
  rcases e with a|a
  · exact ⟨_,.inl (rep _ a)⟩
  · have b : cross (bot P) (Cuts.flip v)=1 := by
      simp only [cross,Cuts.flip] at a ⊢;grind
    exact ⟨_,symm _ _ (.inr (rep _ b).symm)⟩
theorem unique (P : Mat R) (h : oriented P) (x y : R) :
    same (ray P x) (ray P y) ↔ x=y := by
  constructor
  · intro a
    have e : cross (ray P x) (ray P y) = 0 := by
      rcases a with a|a <;> rw [a] <;> simp only [cross,Cuts.flip] <;> grind
    rw [difference _ h] at e
    grind
  · intro a;subst y;exact .inl rfl
theorem one_to_one (P : Mat R) (h : oriented P) (t u : Four R)
    (r : alike 6 (render P t) (render P u)) : t=u := by
  have a := (unique P h t.1 u.1).mp (r 2 (by decide))
  have b := (unique P h t.2.1 u.2.1).mp (r 3 (by decide))
  have c := (unique P h t.2.2.1 u.2.2.1).mp (r 4 (by decide))
  have d := (unique P h t.2.2.2 u.2.2.2).mp (r 5 (by decide))
  exact Prod.ext a (Prod.ext b (Prod.ext c d))
theorem formula (P : Mat R) (h : oriented P) (t : Four R) :
    satisfies wheel (render P t) ↔ accepts t := by
  have e (x y : R) : edge (ray P x) (ray P y) ↔ sign (y-x) := by
    rw [swap_edge,edge,difference P h]
  have r (x : R) : edge (bot P) (ray P x) := .inl (normal _ h _)
  have z (x : R) : edge (top P) (ray P x) ↔ sign x := by
    rw [←initial,e,show x-0=x by grind]
  have l : edge (bot P) (top P) := .inl h
  have g : wheel=[(0,5),(0,1),(1,2),(2,3),(3,4),(4,5),(0,2),(0,3),(0,4),(1,5)] := rfl
  rw [g]
  simp [satisfies,render,l,r,z,e,accepts]
theorem complete (P : Mat R) (h : oriented P) (x : MapV R)
    (m : start P x) (g : satisfies wheel x) :
    ∃ t, accepts t ∧ alike 6 (render P t) x := by
  have r (i : Nat) (a : (0,i) ∈ wheel) : ∃ y, same (ray P y) (x i) := by
    obtain ⟨y,b⟩ := represented _ h (x i) ((keep _ _ _ _ m.1 (.inl rfl)).mp (g _ a))
    exact ⟨y,symm _ _ b⟩
  obtain ⟨a,u⟩ := r 2 (by decide)
  obtain ⟨b,v⟩ := r 3 (by decide)
  obtain ⟨c,w⟩ := r 4 (by decide)
  obtain ⟨d,z⟩ := r 5 (by decide)
  let t := (a,b,c,d)
  have k : alike 6 (render P t) x := by
    intro i l
    match i with
    | 0 => exact symm _ _ m.1
    | 1 => exact m.2
    | 2 => exact u
    | 3 => exact v
    | 4 => exact w
    | 5 => exact z
    | i+6 => omega
  refine ⟨t,(formula P h t).mp ?_,k⟩
  intro i l
  have bounds : ∀ i ∈ wheel, i.1 < 6 ∧ i.2 < 6 := by
    rw [show wheel=[(0,5),(0,1),(1,2),(2,3),(3,4),(4,5),(0,2),(0,3),(0,4),(1,5)] from rfl]
    simp
  exact (keep _ _ _ _ (k _ (bounds _ l).1) (k _ (bounds _ l).2)).mpr (g _ l)
def inject (x : MapV R) :=
  ((List.range 6).map x).Pairwise (fun a b => ¬same a b)
theorem injection (P : Mat R) (h : oriented P) (nz : (0:R)≠1) (t : Four R) :
    inject (render P t) ↔ simple t := by
  have ne (x : R) : ¬same (bot P) (ray P x) := by
    intro k
    apply nz
    rw [←normal P h x]
    rcases k with k|k <;> rw [k] <;> simp only [cross,Cuts.flip] <;> grind
  unfold inject
  rw [show List.range 6=[0,1,2,3,4,5] from rfl]
  simp [render,simple,←initial,ne,unique P h]
theorem criterion (x : MapV R) :
    inject x ↔ ∀ i j : Nat, i<j → j<6 → ¬same (x i) (x j) := by
  simp only [inject,List.pairwise_iff_getElem,List.length_map,List.length_range,
    List.getElem_map,List.getElem_range]
  exact ⟨fun k i j l r => k i j (by omega) r l,fun k i j _ r l => k i j l r⟩
theorem invariant (x y : MapV R) (a : alike 6 x y) : inject x ↔ inject y := by
  rw [criterion,criterion]
  constructor
  · exact fun f i j u v k => f i j u v
      (compose _ _ _ (a i (by omega)) (compose _ _ _ k (symm _ _ (a j v))))
  · exact fun f i j u v k => f i j u v
      (compose _ _ _ (symm _ _ (a i (by omega))) (compose _ _ _ k (a j v)))
end Wheel
end
section
-- WheelSteps
open Lean.Grind Cuts Strata Wheel Residues
namespace WheelSteps
variable {p : Nat} [NeZero p]
def choices (p : Nat) [NeZero p] : List (Fin p) := [1,-1]
def steps (p : Nat) [NeZero p] :=
  let C := choices p
  cart C (cart C (cart C C))
def accumulate (t : Four (Fin p)) : Four (Fin p) :=
  let (a,b,c,d) := t
  (a,a+b,a+b+c,a+b+c+d)
def samples (p : Nat) [NeZero p] :=
  ((steps p).map accumulate).filter (fun t => decide (t.2.2.2=1 ∨ t.2.2.2= -1))
def strict (p : Nat) [NeZero p] :=
  (samples p).filter (fun t => decide ([0,t.1,t.2.1,t.2.2.1,t.2.2.2].Nodup))
theorem sample (t : Four (Fin p)) : t ∈ samples p ↔ accepts t := by
  rcases t with ⟨a,b,c,d⟩
  simp only [samples,List.mem_filter,List.mem_map,decide_eq_true_eq,accepts,sign]
  constructor
  · rintro ⟨⟨⟨k,l,m,n⟩,w,e⟩,u⟩
    simp only [steps,cart_mem,choices,List.mem_cons,List.not_mem_nil,or_false] at w
    simp only [accumulate,Prod.mk.injEq] at e
    grind
  · rintro ⟨x,y,z,w,u⟩
    refine ⟨⟨(a,b-a,c-b,d-c),?_,?_⟩,u⟩
    · simp [steps,cart_mem,choices,x,y,z,w]
    · simp only [accumulate,Prod.mk.injEq];grind
theorem no_dup (h : 3 ≤ p) : (samples p).Nodup := by
  have k : (1:Fin p) ≠ -1 := by
    intro r
    have a : (2:Fin p)=0 := by grind
    have b := congrArg Fin.val a
    change 2%p=0 at b
    rw [Nat.mod_eq_of_lt (by omega)] at b
    contradiction
  have c : (choices p).Nodup := by simp [choices,k]
  apply List.Pairwise.filter
  apply nodup_map _ _ (cart_nd _ _ c (cart_nd _ _ c (cart_nd _ _ c c)))
  rintro ⟨a,b,u,v⟩ _ ⟨d,e,w,z⟩ _ g
  simp only [accumulate,Prod.mk.injEq] at *
  grind
theorem excluded (h : 7 ≤ p) (t : Four (Fin p)) : ¬accepts t := by
  have a : (1:Fin p)≠0 := by
    intro e
    have b := congrArg Fin.val e
    change 1%p=0 at b
    rw [Nat.mod_eq_of_lt (by omega)] at b
    contradiction
  have b : (3:Fin p)≠0 := by
    intro e
    have f := congrArg Fin.val e
    change 3%p=0 at f
    rw [Nat.mod_eq_of_lt (by omega)] at f
    contradiction
  have c : (5:Fin p)≠0 := by
    intro e
    have f := congrArg Fin.val e
    change 5%p=0 at f
    rw [Nat.mod_eq_of_lt (by omega)] at f
    contradiction
  rcases t with ⟨u,v,w,z⟩
  simp only [accepts,sign]
  grind
def unrestricted (p : Nat) : Int := if p=3 then 10 else if p=5 then 2 else 0
def injectionCount (p : Nat) : Int := if p=5 then 2 else 0
theorem three : ((samples 3).length:Int)=unrestricted 3 ∧ ((strict 3).length:Int)=injectionCount 3 := by decide +kernel
theorem five : ((samples 5).length:Int)=unrestricted 5 ∧ ((strict 5).length:Int)=injectionCount 5 := by decide +kernel
theorem values (hp : prime p) (odd : p%2=1) :
    ((samples p).length:Int)=unrestricted p ∧ ((strict p).length:Int)=injectionCount p := by
  have := hp.1
  by_cases h : p=3
  · subst p;exact three
  by_cases k : p=5
  · subst p;exact five
  have e : samples p=[] := List.eq_nil_iff_forall_not_mem.mpr
    fun t m => excluded (by omega) t ((sample t).mp m)
  simp [strict,e,unrestricted,injectionCount,h,k]
end WheelSteps
end
section
-- WheelMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings WalkCover Wheel WheelSteps Residues GraphMass
open scoped Classical
namespace WheelMass
variable {p : Nat} [NeZero p]
noncomputable def score (x : A p) := hit (decide (inject x))
theorem weight (P : Mat (Fin p)) (h : oriented P) (nz : (0:Fin p)≠1) :
    total ((samples p).map (render P)) score=((strict p).length:Int) := by
  rw [strict,mass]
  simp only [total,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [score,injection P h nz,simple]
theorem unique_mass (P : Mat (Fin p)) (h : oriented P) (k : 3 ≤ p)
    (x : A p) (g : satisfies wheel x) :
    total ((samples p).map (render P)) (fun y => hit (decide (alike 6 y x))) =
    hit (decide (same (x 0) (bot P))) * hit (decide (same (top P) (x 1))) := by
  let q (t : Four (Fin p)) := decide (alike 6 (render P t) x)
  have eq : total ((samples p).map (render P)) (fun y => hit (decide (alike 6 y x))) =
      (((samples p).filter q).length:Int) := by
    rw [mass]
    simp only [total,List.map_map,q,Function.comp_def]
  rw [eq]
  by_cases m : start P x
  · obtain ⟨t,i,d⟩ := Wheel.complete _ h x m g
    have f : ((samples p).filter q).Perm [t] := by
      apply (List.perm_ext_iff_of_nodup ((no_dup k).filter _) (by simp)).mpr
      intro u
      simp only [List.mem_filter,q,decide_eq_true_eq,List.mem_singleton,sample]
      constructor
      · exact fun ⟨_,r⟩ => one_to_one _ h u t
          (fun j l => compose _ _ _ (r j l) (symm _ _ (d j l)))
      · rintro rfl;exact ⟨i,d⟩
    rw [f.length_eq]
    simp [hit,m.1,m.2]
  · have e : (samples p).filter q=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro t _ b
      have r := _root_.of_decide_eq_true b
      exact m ⟨symm _ _ (r 0 (by decide)),r 1 (by decide)⟩
    rw [e]
    by_cases b : same (x 0) (bot P)
    · have v : ¬same (top P) (x 1) := fun j => m ⟨b,j⟩
      simp [hit,v]
    · simp [hit,b]
theorem wheel_index (hp : prime p) (odd : p%2=1) (E : List (Mat (Fin p))) (fe : frames E) :
    ∃ L : List (A p), index 6 wheel L ∧ (L.length:Int)=(E.length:Int)*unrestricted p ∧
      total L score=(E.length:Int)*injectionCount p := by
  let D (P : Mat (Fin p)) := (samples p).map (render P)
  let L := E.flatMap D
  have nz := nontrivial hp
  refine ⟨L,⟨?_,?_⟩,?_,?_⟩
  · intro x m
    obtain ⟨P,i,j⟩ := List.mem_flatMap.mp m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp j
    have r := (formula P (fe.1 _ i) t).mpr ((sample t).mp k)
    exact ⟨cycle_live nz 6 (by decide) _ ((WalkIndex.append_ok _ _ _).mp r).1,r⟩
  · rintro x ⟨l,g⟩
    have e := ((border _ _).mp ((WalkIndex.append_ok _ _ _).mp g).1).2 0 (by decide)
    rw [Mobius.flat_total,←fe.2 (x 0) (x 1) (l 0 (by decide)) (l 1 (by decide)) e]
    apply eq_total
    have := hp.1
    exact fun P i => unique_mass P (fe.1 _ i) (by omega) x g
  · have t := Mobius.flat_total E D (fun _ => 1)
    simp only [Farey.entries,Int.mul_one,D,List.length_map,(values hp odd).1] at t
    exact t
  · rw [Mobius.flat_total,←Farey.entries]
    apply eq_total
    exact fun P i => (weight P (fe.1 _ i) nz).trans (values hp odd).2
theorem unchanged (f g : Nat → Nat) (r : Relabel.permutes 6 f g)
    (x : A p) : score (x ∘ g) = score x := by
  have order (y : A p) : inject y ↔ ∀ i j : Nat, i<6 → j<6 → same (y i) (y j) → i=j := by
    rw [criterion]
    constructor
    · intro d i j a b e
      by_cases k : i<j
      · exact False.elim (d i j k b e)
      by_cases l : j<i
      · exact False.elim (d j i l a (symm _ _ e))
      omega
    · intro d i j k l e
      have := d i j (by omega) l e
      omega
  have iff1 : inject (x ∘ g) ↔ inject x := by
    rw [order,order]
    constructor
    · intro d i j a b e
      have v := d (f i) (f j) (r i a).1 (r j b).1
      simp only [Function.comp_apply,(r i a).2.2.2,(r j b).2.2.2] at v
      simpa only [(r i a).2.2.2,(r j b).2.2.2] using congrArg g (v e)
    · intro d i j a b e
      have v := d (g i) (g j) (r i a).2.1 (r j b).2.1 e
      simpa only [(r i a).2.2.1,(r j b).2.2.1] using congrArg f v
  simp only [score,iff1]
theorem scale_right {X : Type} (l : List X) (u : Int) (f : X → Int) :
    total l (fun a => f a * u) = total l f * u := by
  rw [Int.mul_comm _ u,←scale]
  exact eq_total _ _ _ fun x _ => Int.mul_comm _ _
theorem independent (s : Graph) (L K : List (A p)) (u : index 6 s L) (v : index 6 s K) :
    total L score=total K score := by
  let F (x y : A p) := hit (decide (alike 6 y x)) * score x
  have e : total L (fun x => total K (F x)) = total L score := by
    apply eq_total
    intro x m
    have a := v.2 x (u.1 _ m)
    unfold F
    rw [scale_right,a,Int.one_mul]
  have d : total K (fun y => total L (fun x => F x y)) = total K score := by
    apply eq_total
    intro y m
    have a := u.2 y (v.1 _ m)
    calc
      _ = total L (fun x => hit (decide (alike 6 x y)) * score y) := by
        apply eq_total
        intro x _
        have r : alike 6 x y ↔ alike 6 y x :=
          ⟨fun h i a => symm _ _ (h i a),fun h i a => symm _ _ (h i a)⟩
        by_cases h : alike 6 x y
        · simp [F,score,h,r.mp h,invariant _ _ h]
        · simp [F,hit,h,mt r.mpr h]
      _ = _ := by rw [scale_right,a,Int.one_mul]
  rw [swap] at e
  exact e.symm.trans d
end WheelMass
end
section
-- Assignments
open Lean.Grind Cuts Farey Sieve Labelled Delete
open scoped Classical
namespace Assignments
abbrev Clause := Nat × Nat × Nat
abbrev Tests := List Clause
abbrev Config (R : Type) [Field R] := Nat → Frame R
variable {R : Type} [Field R]
theorem seedDet : cross ((1:R),0) (0,1) = 1 := by simp only [cross];grind
def seed : Frame R := ⟨(1,0),(0,1),seedDet⟩
def put (x : Config R) (i : Nat) (z : Frame R) : Config R :=
  fun j => if j=i then z else x j
def runs (X : List (Frame R)) : List Nat → List (Config R)
  | [] => [fun _ => seed]
  | i::l => (runs X l).flatMap (fun x => X.map (put x i))
theorem step (X : List (Frame R)) (i : Nat) (l : List Nat) (f : Config R → Int) :
    total (runs X (i::l)) f=total (runs X l) (fun x => total X (fun z => f (put x i z))) := by
  rw [runs,Mobius.flat_total]
  simp only [total,List.map_map,Function.comp_def]
theorem reorder (X : List (Frame R)) (l m : List Nat) (p : l.Perm m) (f : Config R → Int) :
    total (runs X l) f=total (runs X m) f := by
  induction p generalizing f with
  | nil => rfl
  | cons i _ ih => rw [step,step,ih]
  | trans _ _ a b => exact (a f).trans (b f)
  | swap i j l =>
    by_cases h : i=j
    · subst j;rfl
    simp only [step]
    apply eq_total
    intro x _
    rw [swap]
    apply eq_total
    intro a _
    apply eq_total
    intro b _
    apply congrArg f
    funext k
    simp only [put];grind
def relation (t : Nat) (u v : Frame R) : Prop :=
  if t=1 then sign (cross u.x v.x) else if t=0 then cross u.x v.x=0 else same u.x v.x
def holds (x : Config R) (g : Tests) :=
  ∀ d ∈ g, relation d.1 (x d.2.1) (x d.2.2)
noncomputable def ind (b : Prop) : Int := if b then 1 else 0
noncomputable def card (X : List (Frame R)) (l : List Nat) (g : Tests) :=
  total (runs X l) (fun x => ind (holds x g))
theorem times (a b : Prop) : ind (a ∧ b)=ind a * ind b := by
  by_cases h : a <;> simp [ind,h]
theorem cons (x : Config R) (t a b : Nat) (g : Tests) :
    holds x ((t,a,b)::g) ↔ relation t (x a) (x b) ∧ holds x g := by
  simp only [holds,List.forall_mem_cons]
theorem rev (t : Nat) (u v : Frame R) : relation t u v ↔ relation t v u := by
  unfold relation
  split
  · exact Embeddings.swap_edge _ _
  split
  · simp only [cross];grind
  · exact ⟨Embeddings.symm _ _,Embeddings.symm _ _⟩
def norm (d : Clause) : Clause := (d.1,min d.2.1 d.2.2,max d.2.1 d.2.2)
theorem normal (x : Config R) (g : Tests) : holds x (g.map norm) ↔ holds x g := by
  have h (d : Clause) : relation (norm d).1 (x (norm d).2.1) (x (norm d).2.2) ↔
      relation d.1 (x d.2.1) (x d.2.2) := by
    by_cases k : d.2.1≤d.2.2
    · simp only [norm,Nat.min_eq_left k,Nat.max_eq_right k]
    · have e : d.2.2≤d.2.1 := by omega
      simp only [norm,Nat.min_eq_right e,Nat.max_eq_left e]
      exact rev _ _ _
  simp only [holds,List.forall_mem_map,h]
def similar (g h : Tests) :=
  let a := g.map norm
  let b := h.map norm
  a.all (fun d => decide (d ∈ b)) && b.all (fun d => decide (d ∈ a))
theorem congruent (x : Config R) (g h : Tests) (p : similar g h) :
    holds x g ↔ holds x h := by
  simp only [similar,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at p
  rw [←normal x g,←normal x h]
  exact ⟨fun k d m => k d (p.2 d m),fun k d m => k d (p.1 d m)⟩
theorem change (X : List (Frame R)) (l m : List Nat) (g h : Tests)
    (p : l.Perm m) (q : similar g h) : card X l g = card X m h := by
  unfold card
  rw [reorder X l m p]
  exact eq_total _ _ _ fun x _ => congrArg ind (propext (congruent _ _ _ q))
theorem plus {T : Type} (l : List T) (f g : T → Int) :
    total l (fun t => f t + g t)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at *;omega
theorem minus {T : Type} (l : List T) (f g : T → Int) :
    total l (fun t => f t - g t)=total l f-total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at *;omega
end Assignments
end
section
-- IndexSum
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Embeddings
open scoped Classical
namespace IndexSum
variable {R : Type} [Field R]
def graph (s : Graph) : Tests := s.map (fun d => (1,d))
def points (x : Config R) : MapV R := fun i => (x i).x
theorem graph_iff (s : Graph) (x : Config R) :
    holds x (graph s) ↔ satisfies s (points x) := by
  simp only [graph,holds,List.forall_mem_map,satisfies]
  rfl
theorem lives (x : Config R) (n : Nat) : live n (points x) := by
  intro i _ e
  have h := (x i).det
  unfold points at e
  rw [e] at h
  simp only [cross] at h;grind
theorem equivalent (n : Nat) (s : Graph) (b : Relabel.within n s)
    (x y : MapV R) (r : alike n x y) (h : satisfies s x) : satisfies s y := by
  intro d m
  exact (keep _ _ _ _ (r _ (b d m).1) (r _ (b d m).2)).mp (h d m)
def matchesOn (y : MapV R) (l : List Nat) (x : Config R) :=
  ∀ i ∈ l, same (y i) (points x i)
theorem one (X : List (Frame R)) (h : transversal X) (y : MapV R) (l : List Nat)
    (d : l.Nodup) (nz : ∀ i ∈ l, y i≠(0,0)) :
    total (runs X l) (fun x => ind (matchesOn y l x))=1 := by
  induction l with
  | nil => simp [runs,total,ind,matchesOn]
  | cons a l ih =>
    obtain ⟨na,t⟩ := List.nodup_cons.mp d
    obtain ⟨v,hv⟩ := frame_exists _ (nz a (by simp))
    rw [Assignments.step,← ih t (fun i m => nz i (by simp [m]))]
    apply eq_total
    intro x _
    have e (z : Frame R) : matchesOn y (a::l) (put x a z) ↔
        matchesOn y l x ∧ same v.x z.x := by
      have aux (i : Nat) (m : i ∈ l) : put x a z i=x i := by
        have k : i≠a := fun e => na (e ▸ m)
        simp [put,k]
      unfold matchesOn
      rw [List.forall_mem_cons,and_comm,hv]
      simp only [points]
      have j : put x a z a=z := by simp [put]
      rw [j]
      exact and_congr (forall_congr' fun i => forall_congr' fun m => by rw [aux i m]) Iff.rfl
    simp only [e,times,scale]
    have u : total X (fun z => ind (same v.x z.x))=1 := by
      rw [← h v]
      apply eq_total
      intro z _
      change ind _ = hit (decide (same v.x z.x))
      simp [hit,ind]
    rw [u,Int.mul_one]
theorem from_index (X : List (Frame R)) (h : transversal X) (n : Nat)
    (s : Graph) (b : Relabel.within n s) (m : Int) (r : realizes R n s m) :
    card X (List.range n) (graph s)=m := by
  obtain ⟨L,⟨f,u⟩,rfl⟩ := r
  let F (x : Config R) (y : MapV R) := hit (decide (alike n y (points x)))
  have t : card X (List.range n) (graph s) =
      total (runs X (List.range n)) (fun x => total L (F x)) := by
    apply eq_total
    intro x _
    rw [graph_iff]
    by_cases k : satisfies s (points x)
    · rw [ind,ite_eq_left k]
      exact (u _ ⟨lives _ _,k⟩).symm
    · have v : total L (F x)=total L (fun _ => 0) := by
        apply eq_total
        intro y a
        have no : ¬alike n y (points x) := fun e => k (equivalent _ _ b _ _ e (f _ a).2)
        simp [F,hit,no]
      rw [v,entries];simp [ind,k]
  rw [t,swap]
  have z : total L (fun _ => 1)=(L.length:Int) := by rw [entries,Int.mul_one]
  rw [←z]
  apply eq_total
  intro y a
  rw [←one X h y _ List.nodup_range (fun i q => (f _ a).1 i (List.mem_range.mp q))]
  apply eq_total
  intro x _
  have e : matchesOn y (List.range n) x ↔ alike n y (points x) := by
    simp only [matchesOn,List.mem_range,alike]
  rw [e]
  by_cases k : alike n y (points x) <;> simp [F,hit,ind,k]
end IndexSum
end
section
-- Fusion
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments
open scoped Classical
namespace Fusion
variable {R : Type} [Field R]
def replaceAt (i a : Nat) (g : Tests) : Tests :=
  g.map (fun d => (d.1,if d.2.1=i then a else d.2.1,if d.2.2=i then a else d.2.2))
theorem substitute (i a : Nat) (g : Tests) (x : Config R) :
    holds (put x i (x a)) g ↔ holds x (replaceAt i a g) := by
  simp only [replaceAt,holds,put,List.forall_mem_map]
  apply forall_congr'
  intro d
  split <;> split <;> rfl
theorem left (t : Nat) (u v w : Frame R) (h : same u.x v.x) :
    relation t u w ↔ relation t v w := by
  unfold relation
  split
  · exact signed_edge _ _ _ h
  split
  · rcases h with h|h <;> rw [h] <;> simp only [cross,Cuts.flip] <;> grind
  · exact same_iff _ _ _ h
theorem edit (x : Config R) (i : Nat) (u v : Frame R) (h : same u.x v.x) (g : Tests) :
    holds (put x i u) g ↔ holds (put x i v) g := by
  have e (a : Nat) : same (put x i u a).x (put x i v a).x := by
    unfold put;split
    · exact h
    · exact .inl rfl
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  rw [left _ _ _ _ (e _),rev,left _ _ _ _ (e _),rev]
theorem same_total (X : List (Frame R)) (h : transversal X) (u : Frame R) :
    total X (fun v => ind (same u.x v.x))=1 := by
  rw [←h u]
  apply eq_total
  intro v _
  change ind _=hit (decide (same u.x v.x))
  simp [ind,hit]
theorem merge (X : List (Frame R)) (h : transversal X) (l : List Nat) (i a : Nat)
    (g : Tests) (d : a≠i) :
    card X (i::l) ((2,a,i)::g)=card X l (replaceAt i a g) := by
  rw [card,Assignments.step,card]
  apply eq_total
  intro x _
  have e (z : Frame R) :
      ind (holds (put x i z) ((2,a,i)::g)) =
      ind (holds x (replaceAt i a g)) * ind (same (x a).x z.x) := by
    rw [cons,←substitute]
    have y : relation 2 (put x i z a) (put x i z i) ↔ same (x a).x z.x := by
      simp [relation,put,d]
    rw [y,and_comm,times]
    by_cases k : same (x a).x z.x
    · rw [edit _ _ _ _ k]
    · simp [ind,k]
  simp only [e,scale,same_total _ h,Int.mul_one]
def avoids (i : Nat) (g : Tests) :=
  g.all (fun d => decide (d.2.1≠i ∧ d.2.2≠i))
theorem unchanged (i : Nat) (g : Tests) (n : avoids i g)
    (x : Config R) (z : Frame R) : holds (put x i z) g ↔ holds x g := by
  simp only [avoids,List.all_eq_true,decide_eq_true_eq] at n
  unfold holds
  apply forall_congr'
  intro d
  apply forall_congr'
  intro m
  simp [put,(n _ m).1,(n _ m).2]
end Fusion
end
section
-- Integrate
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion
open scoped Classical
namespace Integrate
variable {R : Type} [Field R]
def good (X : List (Frame R)) (p : Int) :=
  transversal X ∧ (2:R)≠0 ∧ (3:R)≠0 ∧
  ∃ l : List R, l.Nodup ∧ (∀ x, x ∈ l) ∧ (l.length:Int)=p
theorem vertex (X : List (Frame R)) (a : Nat) : card X [a] []=(X.length:Int) := by
  rw [card,Assignments.step]
  simp [runs,total,holds,ind]
  simpa only [total,Int.mul_one] using entries X 1
theorem edge_weight (v w : Frame R) :
    ind (relation 1 v w)=hit (edge v w) := by simp [ind,relation,hit,edge]
theorem line_weight (v w : Frame R) :
    ind (relation 0 v w)=hit (line v w) := by simp [ind,relation,hit,line]
theorem same_weight (v w : Frame R) :
    ind (relation 2 v w)=hit (v == w) := by
  change ind (same v.x w.x)=hit (decide (same v.x w.x))
  simp [ind,hit]
theorem leaf {X : List (Frame R)} {p : Int} (q : good X p)
    (l : List Nat) (i a : Nat) (g : Tests) (d : a≠i) (n : avoids i g) :
    card X (i::l) ((1,a,i)::g)=p * card X l g := by
  obtain ⟨h,_,_,m,nd,f,rfl⟩ := q
  rw [card,Assignments.step,card,←scale]
  apply eq_total
  intro x _
  have t (z : Frame R) : relation 1 (put x i z a) (put x i z i) ↔
      relation 1 (x a) z := by simp [put,d]
  simp only [cons,t,unchanged _ _ n,times,edge_weight,WheelMass.scale_right,degree m nd f X h]
theorem two {X : List (Frame R)} {p : Int} (q : good X p) (v w : Frame R) (t : Nat)
    (s : t=0 ∨ t=1) :
    total X (fun z => ind (relation 1 v z)*ind (relation t z w)) =
      if t=0 then 1-ind (relation 0 v w)
      else 2*(1-ind (relation 0 v w))+p*ind (relation 2 v w) := by
  obtain ⟨h,o,_,m,nd,f,rfl⟩ := q
  rcases s with rfl|rfl
  · simp only [edge_weight,line_weight,ite_true]
    rw [measure m nd f X h v _ (line_inv w),lines m nd f]
  · simp only [edge_weight,line_weight,same_weight]
    rw [measure m nd f X h v _ (adj_inv w)]
    change Mixing.walks (nb m) edge w 1 v = _ + _
    rw [common_count m nd f o,Int.add_comm]
theorem pair {X : List (Frame R)} {p : Int} (q : good X p) (l : List Nat)
    (i a b t : Nat) (g : Tests) (d : a≠i ∧ b≠i ∧ (t=0 ∨ t=1)) (n : avoids i g) :
    card X (i::l) ((1,a,i)::(t,i,b)::g)=
      if t=0 then card X l g - card X l ((0,a,b)::g)
      else 2*(card X l g - card X l ((0,a,b)::g))+p*card X l ((2,a,b)::g) := by
  have e (x : Config R) : total X (fun z =>
      ind (holds (put x i z) ((1,a,i)::(t,i,b)::g))) =
      (if t=0 then 1-ind (relation 0 (x a) (x b)) else
        2*(1-ind (relation 0 (x a) (x b)))+p*ind (relation 2 (x a) (x b))) *
        ind (holds x g) := by
    rw [←two q _ _ t d.2.2,←WheelMass.scale_right]
    apply eq_total
    intro z _
    simp only [cons,unchanged _ _ n,times,put,ite_true,ite_eq_right d.1,ite_eq_right d.2.1,
      Int.mul_assoc]
  rw [card,Assignments.step]
  simp only [e]
  split
  · simp_all only [ite_true,card,cons,times,←minus]
    apply eq_total
    intro x _;grind
  · simp only [card,cons,times,←plus,←minus,←scale]
    apply eq_total
    intro x _;grind
end Integrate
end
section
-- Collisions
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate
open scoped Classical
namespace Collisions
variable {R : Type} [Field R]
theorem impossible (u v : Frame R) (h : relation 1 u v) (a : relation 0 u v) : False := by
  simp only [relation,sign,ite_true,show ¬(0:Nat)=1 by decide,ite_false] at h a
  grind
theorem line_of_same (u v : Frame R) (e : relation 2 u v) : relation 0 u v := by
  change cross u.x v.x = 0
  change same u.x v.x at e
  rcases e with e|e <;> rw [e] <;> simp only [cross,Cuts.flip] <;> grind
theorem joint (u v z : Frame R) (a : relation 1 u z) (b : relation 1 v z) :
    relation 0 u v ↔ relation 2 u v := by
  refine ⟨?_,line_of_same _ _⟩
  intro k
  change cross u.x v.x=0 at k
  have r : sign (cross z.x v.x) := (rev _ _ _).mp b
  rcases (show sign (cross u.x z.x) from a) with e|e
  · exact (identify _ _ _ e k).mp r
  · have h : cross u.x (Cuts.flip z.x)=1 := by simp only [cross,Cuts.flip] at *;grind
    apply (identify _ _ _ h k).mp
    simp only [cross,sign,Cuts.flip] at r ⊢;grind
theorem pluecker (u v c d : Frame R) :
    cross u.x v.x * cross c.x d.x =
    cross u.x c.x * cross v.x d.x - cross u.x d.x * cross v.x c.x := by
  simp only [cross];grind
theorem four (h : (3:R)≠0) (u v c d : Frame R)
    (a : relation 1 u v) (b : relation 1 u c) (f : relation 1 u d)
    (j : relation 1 v c) (k : relation 1 v d) (m : relation 1 c d) : False := by
  have e := pluecker u v c d
  simp only [relation,ite_true,sign] at a b f j k m
  grind
theorem color (u v c d : Frame R) (n : ¬relation 2 u v)
    (a : relation 1 u c) (b : relation 1 v c) (f : relation 1 u d) (j : relation 1 v d)
    (w : cross u.x c.x=cross v.x c.x ↔ cross u.x d.x=cross v.x d.x) :
    relation 2 c d := by
  have k : cross u.x v.x ≠ 0 := mt (joint _ _ _ a b).mp n
  have z := Field.mul_inv_cancel k
  have e := (common _ _ c.x _ z _ _).mp ⟨rfl,rfl⟩
  have r := (common _ _ d.x _ z _ _).mp ⟨rfl,rfl⟩
  change same c.x d.x
  simp only [relation,ite_true,sign] at a b f j
  have q : (cross u.x c.x=cross u.x d.x ∧ cross v.x c.x=cross v.x d.x) ∨
      (cross u.x c.x= -cross u.x d.x ∧ cross v.x c.x= -cross v.x d.x) := by grind
  rcases q with ⟨q,t⟩|⟨q,t⟩
  · left;rw [q,t] at e;exact e.trans r.symm
  · right;rw [q,t] at e
    simp only [Cuts.flip]
    grind
theorem five (u v c d e : Frame R)
    (a : relation 1 u c) (b : relation 1 v c)
    (f : relation 1 u d) (j : relation 1 v d)
    (k : relation 1 u e) (m : relation 1 v e) :
    relation 2 u v ∨ relation 2 c d ∨ relation 2 c e ∨ relation 2 d e := by
  by_cases n : relation 2 u v
  · exact .inl n
  have r := color u v c d n a b f j
  have s := color u v c e n a b k m
  have t := color u v d e n f j k m
  grind
end Collisions
end
section
-- Rules
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions
open scoped Classical
namespace Rules
variable {R : Type} [Field R]
def contains (g f : Tests) := f.all (fun d => decide (norm d ∈ g))
theorem subset (g f : Tests) (h : contains g f) (x : Config R) (b : holds x g) : holds x f := by
  apply (normal _ _).mp
  simp only [contains,List.all_eq_true,decide_eq_true_eq] at h
  intro d m
  obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
  exact b _ (h _ i)
theorem extinct (X : List (Frame R)) (l : List Nat) (g : Tests)
    (a : ∀ x : Config R, ¬holds x g) : card X l g=0 := by
  simp only [card,ind,a,ite_false,entries,Int.mul_zero]
theorem clash (X : List (Frame R)) (l : List Nat) (g : Tests) (a b : Nat)
    (t : contains g [(1,a,b),(0,a,b)]) : card X l g=0 := by
  apply extinct
  intro x h
  have k := subset _ _ t x h
  simp only [cons] at k
  exact impossible _ _ k.1 k.2.1
theorem loop (X : List (Frame R)) (l : List Nat) (g : Tests) (a : Nat)
    (t : contains g [(1,a,a)]) : card X l g=0 := by
  apply extinct
  intro x h
  have k := (cons _ _ _ _ _).mp (subset _ _ t x h)
  exact impossible _ _ k.1 (line_of_same _ _ (.inl rfl))
theorem clique {X : List (Frame R)} {p : Int} (q : good X p)
    (l : List Nat) (g : Tests) (a b c d : Nat)
    (t : contains g [(1,a,b),(1,a,c),(1,a,d),(1,b,c),(1,b,d),(1,c,d)]) : card X l g=0 := by
  apply extinct
  intro x h
  have k := subset _ _ t x h
  simp only [cons] at k
  exact four q.2.2.1 _ _ _ _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
theorem force (X : List (Frame R)) (l : List Nat) (g : Tests) (a b c : Nat)
    (t : contains g [(1,a,c),(1,b,c)]) :
    card X l ((0,a,b)::g) = card X l ((2,a,b)::g) := by
  apply eq_total
  intro x _
  rw [cons,cons]
  by_cases h : holds x g
  · have k := subset _ _ t x h
    simp only [cons] at k
    rw [joint _ _ _ k.1 k.2.1]
  · simp [ind,h]
theorem chain (x y z : Frame R) :
    relation 2 x y → relation 2 y z → relation 2 x z := Embeddings.compose _ _ _
theorem shared (X : List (Frame R)) (l : List Nat) (g : Tests) (a b c d e : Nat)
    (t : contains g [(1,a,c),(1,b,c),(1,a,d),(1,b,d),(1,a,e),(1,b,e)]) :
    card X l g =
      card X l ((2,a,b)::g)
      + card X l ((2,c,d)::g) + card X l ((2,c,e)::g) + card X l ((2,d,e)::g)
      - 2 * card X l ((2,c,d)::(2,c,e)::g)
      - card X l ((2,a,b)::(2,c,d)::g) - card X l ((2,a,b)::(2,c,e)::g)
      - card X l ((2,a,b)::(2,d,e)::g)
      + 2 * card X l ((2,a,b)::(2,c,d)::(2,c,e)::g) := by
  simp only [card,←plus,←minus,←scale]
  apply eq_total
  intro x _
  simp only [cons]
  by_cases h : holds x g
  · have k := subset _ _ t x h
    simp only [cons] at k
    have u := five _ _ _ _ _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
    have r := chain (x c) (x d) (x e)
    have s := chain (x d) (x c) (x e)
    have v := chain (x c) (x e) (x d)
    have w := rev 2 (x c) (x d)
    have y := rev 2 (x d) (x e)
    simp only [h,and_true,ind]
    grind
  · simp [h,ind]
end Rules
end
section
-- Computation
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions Rules
namespace Computation
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def decode (l : List Nat) : Tests := l.map fun k => (k/100,k/10%10,k%10)
theorem align {l m : List Nat} {g h : Tests} {n : Int} (e : card X m h=n)
    (c : l.Perm m ∧ similar g h=true) : card X l g=n :=
  (Assignments.change X l m g h c.1 c.2).trans e
theorem aliasing (q : good X p) {l m : List Nat} {g h : Tests} {n : Int} {a b : Nat}
    (e : card X m h=n) (c : a≠b ∧ l.Perm (b::m) ∧ similar (replaceAt b a g) h=true) :
    card X l ((2,a,b)::g)=n := by
  have move (f : Tests) : card X l f=card X (b::m) f :=
    reorder X l (b::m) c.2.1 _
  rw [move,merge _ q.1 _ _ _ _ c.1]
  exact align e ⟨.refl _,c.2.2⟩
theorem adjacent (q : good X p) (l : List Nat) (i a b : Nat) (g : Tests)
    (c : a≠i ∧ b≠i ∧ avoids i g=true ∧ contains g [(1,a,b)]=true) :
    card X (i::l) ((1,a,i)::(1,i,b)::g) = 2*card X l g := by
  have z (t : Nat) (d : t=0 ∨ t=2) : card X l ((t,a,b)::g)=0 := by
    apply extinct
    intro x h
    obtain ⟨r,s⟩ := (cons _ _ _ _ _).mp h
    have e := ((cons _ _ _ _ _).mp (subset _ _ c.2.2.2 x s)).1
    rcases d with rfl|rfl
    · exact impossible _ _ e r
    · exact impossible _ _ e (line_of_same _ _ r)
  rw [pair q _ _ _ _ _ _ ⟨c.1,c.2.1,.inr rfl⟩ c.2.2.1,z 0 (by decide),z 2 (by decide)]
  simp
theorem fork (q : good X p) (l : List Nat) (i a b u t : Nat) (g : Tests)
    (c : a≠i ∧ b≠i ∧ (t=0 ∨ t=1) ∧ avoids i g=true ∧ contains g [(1,a,u),(1,b,u)]=true)
    {r s : Int} (v : card X l g=r) (w : card X l ((2,a,b)::g)=s) :
    card X (i::l) ((1,a,i)::(t,i,b)::g) = if t=0 then r-s else 2*(r-s)+p*s := by
  rw [pair q _ _ _ _ _ _ ⟨c.1,c.2.1,c.2.2.1⟩ c.2.2.2.1,force _ _ _ _ _ _ c.2.2.2.2,v,w]
theorem openPair (q : good X p) (l : List Nat) (i a b : Nat) (g : Tests)
    (c : a≠i ∧ b≠i ∧ avoids i g=true)
    {r s z : Int} (v : card X l g=r) (w : card X l ((2,a,b)::g)=s) (u : card X l ((0,a,b)::g)=z) :
    card X (i::l) ((1,a,i)::(1,i,b)::g) = 2*(r-z)+p*s := by
  rw [pair q _ _ _ _ _ _ ⟨c.1,c.2.1,.inr rfl⟩ c.2.2,v,w,u]
  rfl
theorem cluster (l : List Nat) (g : Tests) (a b c d e : Nat)
    (t : contains g [(1,a,c),(1,b,c),(1,a,d),(1,b,d),(1,a,e),(1,b,e)])
    {r s u v w m n j k : Int}
    (h₁ : card X l ((2,a,b)::g)=r)
    (h₂ : card X l ((2,c,d)::g)=s)
    (h₃ : card X l ((2,c,e)::g)=u)
    (h₄ : card X l ((2,d,e)::g)=v)
    (h₅ : card X l ((2,c,d)::(2,c,e)::g)=w)
    (h₆ : card X l ((2,a,b)::(2,c,d)::g)=m)
    (h₇ : card X l ((2,a,b)::(2,c,e)::g)=n)
    (h₈ : card X l ((2,a,b)::(2,d,e)::g)=j)
    (h₉ : card X l ((2,a,b)::(2,c,d)::(2,c,e)::g)=k) :
    card X l g = r+s+u+v-2*w-m-n-j+2*k := by
  rw [shared _ _ _ _ _ _ _ _ t,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
end Computation
end
section
-- FullMaps
open Lean.Grind Farey Cuts Strata Sieve Labelled Embeddings IndexSum Assignments Delete
open scoped Classical
namespace FullMaps
variable {R : Type} [CommRing R]
def matchTests (g : Tests) (x : MapV R) :=
  ∀ d ∈ g, if d.1=1 then sign (cross (x d.2.1) (x d.2.2))
    else if d.1=0 then cross (x d.2.1) (x d.2.2)=0 else same (x d.2.1) (x d.2.2)
noncomputable def count (L : List (MapV R)) (g : Tests) :=
  total L fun x => ind (matchTests g x)
def bounded (n : Nat) (g : Tests) := g.all fun d => decide (d.2.1<n ∧ d.2.2<n)
theorem constant (n : Nat) (g : Tests) (b : bounded n g)
    (x y : MapV R) (e : alike n x y) : matchTests g x ↔ matchTests g y := by
  apply forall_congr'
  intro d
  apply forall_congr'
  intro m
  obtain ⟨i,j⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp b d m)
  have u := e d.2.1 i
  have v := e d.2.2 j
  split
  · exact Embeddings.keep _ _ _ _ u v
  split
  · rcases u with u|u <;> rcases v with v|v <;> rw [u,v] <;> simp only [cross,Cuts.flip] <;> grind
  · exact ⟨fun a => compose _ _ _ (Embeddings.symm _ _ u) (compose _ _ _ a v),
      fun a => compose _ _ _ u (compose _ _ _ a (Embeddings.symm _ _ v))⟩
theorem agree (n : Nat) (g : Tests) (b : bounded n g)
    (L M : List (MapV R)) (a : Embeddings.index n [] L) (c : Embeddings.index n [] M) :
    count L g=count M g := by
  let f (x y : MapV R) := ind (matchTests g x) * hit (decide (alike n y x))
  have e : total L (fun x => total M (f x))=count L g := by
    apply eq_total
    intro x m
    unfold f
    rw [scale,c.2 _ (a.1 _ m),Int.mul_one]
  rw [←e,swap]
  apply eq_total
  intro y m
  have t : total L (fun x => ind (matchTests g y)*hit (decide (alike n x y))) =
      ind (matchTests g y) := by rw [scale,a.2 _ (c.1 _ m),Int.mul_one]
  rw [←t]
  apply eq_total
  intro x _
  have d : alike n y x ↔ alike n x y :=
    ⟨fun h i r => Embeddings.symm _ _ (h i r),fun h i r => Embeddings.symm _ _ (h i r)⟩
  by_cases r : alike n x y
  · simp only [f,d,constant n g b x y r]
  · simp [f,d,r,hit]
noncomputable def mass (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then count (Classical.choose e) g else 0
variable {K : Type} [Field K]
def maps (X : List (Frame K)) (n : Nat) : List (MapV K) :=
  (runs X (List.range n)).map points
theorem complete (X : List (Frame K)) (h : transversal X) (n : Nat) :
    Embeddings.index n [] (maps X n) := by
  constructor
  · intro x m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact ⟨lives z n,by simp [satisfies]⟩
  intro y t
  rw [←IndexSum.one X h y (List.range n) List.nodup_range
      (fun i m => t.1 i (List.mem_range.mp m))]
  simp only [total,maps,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  have d : alike n (points x) y ↔ matchesOn y (List.range n) x := by
    simp only [alike,matchesOn,List.mem_range]
    exact ⟨fun a i e => Embeddings.symm _ _ (a i e),fun a i e => Embeddings.symm _ _ (a i e)⟩
  simp [ind,hit,d]
theorem evaluate (X : List (Frame K)) (n : Nat) (g : Tests) :
    count (maps X n) g=card X (List.range n) g := by
  simp only [count,maps,card,total,List.map_map]
  rfl
theorem from_transversal (X : List (Frame K)) (h : transversal X) (n : Nat) (g : Tests)
    (b : bounded n g) : mass K n g = card X (List.range n) g := by
  have e : ∃ L : List (MapV K), Embeddings.index n [] L := ⟨maps X n,complete X h n⟩
  rw [mass,dite_eq_left e,agree n g b _ _ (Classical.choose_spec e) (complete X h n),evaluate]
end FullMaps
end
section
-- Separate
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Fusion Integrate Collisions Rules Computation
open scoped Classical
namespace Separate
variable {R : Type} [Field R] {X : List (Frame R)} {p : Int}
def apart (x : Config R) (h : Tests) :=
  ∀ d ∈ h, ¬same (x d.2.1).x (x d.2.2).x
def plain (g : Tests) := g.filter fun d => d.1 == 1
def tidy (g : Tests) := g.filter fun d => !(d.1 == 0 && d.2.1 == d.2.2)
noncomputable def sift (X : List (Frame R)) (l : List Nat) (g h : Tests) :=
  total (runs X l) fun x => ind (holds x g ∧ apart x h)
noncomputable def inj (X : List (Frame R)) (l : List Nat) (g : Tests) :=
  total (runs X l) fun x => ind (holds x g ∧
    ∀ i ∈ l, ∀ j ∈ l, same (x i).x (x j).x → i=j)
def pairs (l : List Nat) : Tests :=
  l.flatMap fun i => (l.filter (fun j => decide (i<j))).map (fun j => (1,i,j))
theorem apart_pairs (x : Config R) (l : List Nat) :
    apart x (pairs l) ↔ ∀ i ∈ l, ∀ j ∈ l, same (x i).x (x j).x → i=j := by
  have e (i j : Nat) (a : i ∈ l) (b : j ∈ l) (t : i<j) : (1,i,j) ∈ pairs l :=
    List.mem_flatMap.mpr ⟨i,a,List.mem_map.mpr ⟨j,by simp [b,t],rfl⟩⟩
  constructor
  · intro h i a j b c
    rcases Nat.lt_trichotomy i j with t|t|t
    · exact False.elim (h _ (e i j a b t) c)
    · exact t
    · exact False.elim (h _ (e j i b a t) (Embeddings.symm _ _ c))
  intro h d u
  obtain ⟨i,a,v⟩ := List.mem_flatMap.mp u
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp v
  simp only [List.mem_filter,decide_eq_true_eq] at b
  exact fun k => (Nat.ne_of_lt b.2) (h i a j b.1 k)
theorem apart_normal (x : Config R) (h : Tests) : apart x (h.map norm) ↔ apart x h := by
  have e (d : Clause) : same (x (norm d).2.1).x (x (norm d).2.2).x ↔
      same (x d.2.1).x (x d.2.2).x := by
    by_cases k : d.2.1 ≤ d.2.2
    · simp [norm,Nat.min_eq_left k,Nat.max_eq_right k]
    · have r : d.2.2 ≤ d.2.1 := by omega
      simp only [norm,Nat.min_eq_right r,Nat.max_eq_left r]
      exact rev 2 _ _
  simp only [apart,List.forall_mem_map,e]
theorem agree (x : Config R) (h k : Tests) (c : similar h k) : apart x h ↔ apart x k := by
  simp only [similar,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  rw [←apart_normal x h,←apart_normal x k]
  exact ⟨fun a d m => a d (c.2 d m),fun b d m => b d (c.1 d m)⟩
theorem unforced (x : Config R) (g h : Tests) (t : holds x g) :
    apart x (plain g ++ h) ↔ apart x h := by
  constructor
  · exact fun a d m => a d (List.mem_append_right _ m)
  intro a d m
  rcases List.mem_append.mp m with u|u
  · obtain ⟨v,w⟩ := List.mem_filter.mp u
    have z := t _ v
    rw [beq_iff_eq.mp w] at z
    exact fun b => impossible _ _ z (line_of_same _ _ b)
  exact a d u
theorem recode (x : Config R) (g h f k : Tests) (c : similar (tidy g) f)
    (e : similar (plain f ++ h) (plain f ++ k)) :
    (holds x g ∧ apart x h) ↔ (holds x f ∧ apart x k) := by
  have u : holds x g ↔ holds x (tidy g) := by
    constructor
    · exact fun a d m => a d (List.mem_filter.mp m).1
    intro a d m
    by_cases q : d.1=0 ∧ d.2.1=d.2.2
    · rw [q.1,q.2]
      exact line_of_same _ _ (.inl rfl)
    exact a d (List.mem_filter.mpr ⟨m,by simp; grind⟩)
  rw [u,congruent _ _ _ c]
  exact and_congr_right fun t => (unforced _ _ _ t).symm.trans ((agree _ _ _ e).trans (unforced _ _ _ t))
theorem edit_apart (x : Config R) (i : Nat) (u v : Frame R) (h : same u.x v.x) (g : Tests) :
    apart (put x i u) g ↔ apart (put x i v) g := by
  have e (a : Nat) : same (put x i u a).x (put x i v a).x := by
    unfold put;split
    · exact h
    · exact .inl rfl
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  apply not_congr
  change relation 2 _ _ ↔ relation 2 _ _
  rw [left 2 _ _ _ (e _),rev,left 2 _ _ _ (e _),rev]
theorem put_apart (x : Config R) (i a : Nat) (h : Tests) :
    apart (put x i (x a)) h ↔ apart x (replaceAt i a h) := by
  simp only [replaceAt,apart,put,List.forall_mem_map]
  apply forall_congr'
  intro d
  split <;> split <;> rfl
theorem erase (q : good X p) (l : List Nat) (g h : Tests) (a i : Nat) (d : a≠i) :
    sift X (i::l) g ((1,a,i)::h) = sift X (i::l) g h -
      sift X l (replaceAt i a g) (replaceAt i a h) := by
  rw [sift,sift,sift,Assignments.step,Assignments.step,←minus]
  apply eq_total
  intro x _
  have u (z : Frame R) :
      ind (holds (put x i z) g ∧ apart (put x i z) ((1,a,i)::h)) =
      ind (holds (put x i z) g ∧ apart (put x i z) h) -
      ind (holds x (replaceAt i a g) ∧ apart x (replaceAt i a h)) * ind (same (x a).x z.x) := by
    have w : apart (put x i z) ((1,a,i)::h) ↔ ¬same (x a).x z.x ∧ apart (put x i z) h := by
      simp only [apart,List.forall_mem_cons]
      simp [put,d]
    rw [w,←substitute,←put_apart]
    by_cases k : same (x a).x z.x
    · rw [edit _ _ _ _ k,edit_apart _ _ _ _ k]
      simp [ind,k]
    · simp [ind,k]
  simp only [u,minus,scale,same_total _ q.1,Int.mul_one]
theorem branch (q : good X p) (a i : Nat)
    {l m : List Nat} {g h f k : Tests} {u v : Int}
    (base : sift X l g h=u) (sub : sift X m f k=v)
    (c : a≠i ∧ l.Perm (i::m) ∧ similar (tidy (replaceAt i a g)) f=true ∧
        similar (plain f ++ replaceAt i a h) (plain f ++ k)=true) :
    sift X l g ((1,a,i)::h)=u-v := by
  have r (j : Tests) : sift X l g j=sift X (i::m) g j := reorder X _ _ c.2.1 _
  rw [←base,←sub,r,r,erase q m g h _ _ c.1]
  congr 1
  exact eq_total _ _ _ fun x _ => congrArg ind (propext (recode _ _ _ _ _ c.2.2.1 c.2.2.2))
theorem start {l : List Nat} {g : Tests} {v : Int} (a : card X l g=v) :
    sift X l g []=v := by
  simpa [sift,apart,card] using a
theorem finish {l : List Nat} {g h : Tests} {v : Int} (a : sift X l g h=v)
    (t : similar (plain g ++ pairs l) (plain g ++ h)) :
    inj X l g=v := by
  rw [←a]
  apply eq_total
  intro x _
  apply congrArg ind
  apply propext
  rw [←apart_pairs]
  exact and_congr_right fun e => (unforced _ _ _ e).symm.trans ((agree _ _ _ t).trans (unforced _ _ _ e))
theorem blocked (q : good X p) (l : List Nat) (g h : Tests) (a b c d : Nat)
    (t : contains g [(1,a,b),(1,a,c),(1,a,d),(1,b,c),(1,b,d),(1,c,d)]) :
    sift X l g h=0 := by
  have z (x : Config R) : ¬holds x g := by
    intro hu
    have k := subset _ _ t x hu
    simp only [cons] at k
    exact four q.2.2.1 _ _ _ _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
  simp only [sift,ind,z,false_and,ite_false,entries,Int.mul_zero]
theorem conflict (X : List (Frame R)) (l : List Nat) (g h : Tests) (a b : Nat)
    (t : contains g [(1,a,b),(0,a,b)]) :
    sift X l g h=0 := by
  have z (x : Config R) : ¬holds x g := by
    intro hu
    have k := subset _ _ t x hu
    simp only [cons] at k
    exact impossible _ _ k.1 k.2.1
  simp only [sift,ind,z,false_and,ite_false,entries,Int.mul_zero]
end Separate
end
section
-- DistinctIndex
open Lean.Grind Farey Cuts Strata Sieve Labelled Embeddings IndexSum Assignments Delete FullMaps
open scoped Classical
namespace DistinctIndex
variable {R : Type} [CommRing R]
def uniqueImages (n : Nat) (x : MapV R) :=
  ∀ i<n, ∀ j<n, same (x i) (x j) → i=j
def valid (n : Nat) (g : Tests) (x : MapV R) := matchTests g x ∧ uniqueImages n x
noncomputable def number (n : Nat) (L : List (MapV R)) (g : Tests) :=
  total L fun x => ind (valid n g x)
theorem stable (n : Nat) (g : Tests) (b : bounded n g)
    (x y : MapV R) (e : alike n x y) : valid n g x ↔ valid n g y := by
  rw [valid,valid,constant n g b x y e]
  apply and_congr_right
  intro _
  constructor
  · intro u i a j c d
    exact u i a j c (compose _ _ _ (e i a) (compose _ _ _ d (Embeddings.symm _ _ (e j c))))
  · intro u i a j c d
    exact u i a j c (compose _ _ _ (Embeddings.symm _ _ (e i a)) (compose _ _ _ d (e j c)))
theorem agree (n : Nat) (g : Tests) (b : bounded n g)
    (L M : List (MapV R)) (a : Embeddings.index n [] L) (c : Embeddings.index n [] M) :
    number n L g=number n M g := by
  let f (x y : MapV R) := ind (valid n g x) * hit (decide (alike n y x))
  have e : total L (fun x => total M (f x))=number n L g := by
    apply eq_total
    intro x m
    unfold f
    rw [scale,c.2 _ (a.1 _ m),Int.mul_one]
  rw [←e,swap]
  apply eq_total
  intro y m
  have t : total L (fun x => ind (valid n g y)*hit (decide (alike n x y))) =
      ind (valid n g y) := by rw [scale,a.2 _ (c.1 _ m),Int.mul_one]
  rw [←t]
  apply eq_total
  intro x _
  have d : alike n y x ↔ alike n x y :=
    ⟨fun h i r => Embeddings.symm _ _ (h i r),fun h i r => Embeddings.symm _ _ (h i r)⟩
  by_cases r : alike n x y
  · simp only [f,d,stable n g b x y r]
  · simp [f,d,r,hit]
noncomputable def value (T : Type) [CommRing T] (n : Nat) (g : Tests) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then number n (Classical.choose e) g else 0
variable {K : Type} [Field K]
theorem eval (X : List (Frame K)) (n : Nat) (g : Tests) :
    number n (maps X n) g=Separate.inj X (List.range n) g := by
  simp only [number,valid,uniqueImages,maps,Separate.inj,total,List.map_map,List.mem_range]
  rfl
theorem from_index (n : Nat) (g : Tests) (b : bounded n g)
    (L : List (MapV R)) (h : Embeddings.index n [] L) :
    value R n g = number n L g := by
  have e : ∃ L : List (MapV R), Embeddings.index n [] L := ⟨L,h⟩
  rw [value,dite_eq_left e]
  exact agree n g b _ L (Classical.choose_spec e) h
theorem from_transversal (X : List (Frame K)) (h : transversal X) (n : Nat) (g : Tests)
    (b : bounded n g) : value K n g = Separate.inj X (List.range n) g := by
  rw [from_index _ _ b _ (complete X h n),eval]
end DistinctIndex
end
section
-- Pin
open Lean.Grind Cuts Strata Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Residues Embeddings Computation DistinctIndex FullMaps Bases
open scoped Classical
namespace Pin
variable {R : Type} [CommRing R]
def initial (R : Type) [CommRing R] : Mat R := ⟨0,1,1,0⟩
def starts (P : Mat R) (a b : Nat) (x : MapV R) :=
  same (x a) (bot P) ∧ same (top P) (x b)
def meets (n : Nat) (g : Tests) (a b : Nat) (P : Mat R) (x : MapV R) :=
  DistinctIndex.valid n g x ∧ starts P a b x
noncomputable def fibre (n : Nat) (g : Tests) (a b : Nat) (P : Mat R) (L : List (MapV R)) :=
  total L fun x => ind (meets n g a b P x)
noncomputable def fixed (T : Type) [CommRing T] (n : Nat) (g : Tests) (a b : Nat) : Int :=
  if e : ∃ L : List (MapV T), Embeddings.index n [] L then
    fibre n g a b (initial T) (Classical.choose e) else 0
def fits (n : Nat) (g : Tests) (a b : Nat) :=
  bounded n g=true ∧ a<n ∧ b<n ∧ (1,a,b) ∈ g
theorem equivalent {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b)
    (P : Mat R) (x y : MapV R) (e : alike n x y) :
    meets n g a b P x ↔ meets n g a b P y := by
  have i := e a t.2.1
  have j := e b t.2.2.1
  rw [meets,meets,DistinctIndex.stable n g t.1 x y e]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨compose _ _ _ (Embeddings.symm _ _ i) h.1,compose _ _ _ h.2 j⟩
  · intro h
    exact ⟨compose _ _ _ i h.1,compose _ _ _ h.2 (Embeddings.symm _ _ j)⟩
theorem independent {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b)
    (P : Mat R) (L M : List (MapV R)) (u : Embeddings.index n [] L) (v : Embeddings.index n [] M) :
    fibre n g a b P L=fibre n g a b P M := by
  let f (x y : MapV R) := ind (meets n g a b P x)*hit (decide (alike n y x))
  have e : total L (fun x => total M (f x))=fibre n g a b P L := by
    apply eq_total
    intro x h
    unfold f
    rw [scale,v.2 _ (u.1 _ h),Int.mul_one]
  rw [←e,swap]
  apply eq_total
  intro y m
  have z : total L (fun x => ind (meets n g a b P y)*hit (decide (alike n x y))) =
      ind (meets n g a b P y) := by rw [scale,u.2 _ (v.1 _ m),Int.mul_one]
  rw [←z]
  apply eq_total
  intro x _
  have d : alike n y x ↔ alike n x y :=
    ⟨fun h i r => Embeddings.symm _ _ (h i r),fun h i r => Embeddings.symm _ _ (h i r)⟩
  by_cases r : alike n x y
  · simp only [f,d,equivalent t P x y r]
  · simp [f,d,r,hit]
theorem from_index {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b)
    (L : List (MapV R)) (u : Embeddings.index n [] L) :
    fixed R n g a b=fibre n g a b (initial R) L := by
  have e : ∃ L : List (MapV R), Embeddings.index n [] L := ⟨L,u⟩
  rw [fixed,dite_eq_left e]
  exact independent t _ _ _ (Classical.choose_spec e) u
variable {K : Type} [Field K]
theorem move (P : Mat K) (h : oriented P) (n : Nat) (g : Tests) (a b : Nat) (x : MapV K) :
    meets n g a b P (plane P ∘ x) ↔ meets n g a b (initial K) x := by
  have v : bot P=plane P (bot (initial K)) := by
    simp only [initial,bot,plane,Prod.mk.injEq];grind
  have w : top P=plane P (top (initial K)) := by
    simp only [initial,top,plane,Prod.mk.injEq];grind
  simp only [meets,DistinctIndex.valid,matchTests,uniqueImages,starts,Function.comp_apply,
    v,w,Bases.det P h,classes P h]
theorem rotate (P : Mat K) (h : oriented P) (n : Nat)
    (L : List (MapV K)) (t : Embeddings.index n [] L) :
    Embeddings.index n [] (L.map fun x => plane P ∘ x) := by
  have z : plane P (0,0)=(0,0) := by simp [plane];grind
  have w : coords P (0,0)=(0,0) := by simp [coords,cross];grind
  constructor
  · intro y m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    refine ⟨?_,by simp [satisfies]⟩
    intro i k e
    have d := congrArg (coords P) e
    rw [Function.comp_apply,(Bases.inverse P h _).2,w] at d
    exact (t.1 _ u).1 i k d
  intro y r
  have v : live n (coords P ∘ y) := by
    intro i k e
    have d := congrArg (plane P) e
    rw [Function.comp_apply,(Bases.inverse P h _).1,z] at d
    exact r.1 i k d
  rw [←t.2 _ ⟨v,by simp [satisfies]⟩]
  simp only [total,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have u : alike n (plane P ∘ x) y ↔ alike n x (coords P ∘ y) := by
    unfold alike
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    simpa only [Function.comp_apply,(Bases.inverse P h _).1] using classes P h (x i) (coords P (y i))
  simp only [Function.comp_def] at u
  simp only [u]
theorem uniform {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b)
    (L : List (MapV K)) (u : Embeddings.index n [] L) (P : Mat K) (h : oriented P) :
    fibre n g a b P L = fixed K n g a b := by
  rw [from_index t L u,independent t P L _ u (rotate P h n L u)]
  simp only [fibre,total,List.map_map,Function.comp_def]
  have e := move P h n g a b
  simp only [Function.comp_def] at e
  simp only [e]
def catalogue (n : Nat) (g : Tests) (a b : Nat) (D : List (MapV R)) :=
  (∀ x ∈ D, live n x ∧ meets n g a b (initial R) x) ∧
  ∀ y, live n y → meets n g a b (initial R) y →
    total D (fun x => hit (decide (alike n x y)))=1
theorem placements {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b)
    (L : List (MapV R)) (u : Embeddings.index n [] L) (D : List (MapV R))
    (d : catalogue n g a b D) : fixed R n g a b=(D.length:Int) := by
  let f (x y : MapV R) := hit (decide (alike n y x))
  have e : total L (fun x => total D (f x))=fibre n g a b (initial R) L := by
    apply eq_total
    intro x h
    by_cases w : meets n g a b (initial R) x
    · rw [ind,ite_eq_left w]
      exact d.2 _ (u.1 _ h).1 w
    have z : total D (f x)=total D (fun _ => 0) := by
      apply eq_total
      intro y m
      have k : ¬alike n y x := fun i => w ((equivalent t _ _ _ i).mp (d.1 y m).2)
      simp [f,hit,k]
    rw [z,entries]
    simp [ind,w]
  have z : total D (fun _ => 1)=(D.length:Int) := by rw [entries,Int.mul_one]
  rw [from_index t L u,←e,swap,←z]
  apply eq_total
  intro y h
  rw [←u.2 y ⟨(d.1 _ h).1,by simp [satisfies]⟩]
  apply eq_total
  intro x _
  have s : alike n y x ↔ alike n x y :=
    ⟨fun k i r => Embeddings.symm _ _ (k i r),fun k i r => Embeddings.symm _ _ (k i r)⟩
  simp only [f,s]
variable {p : Nat} [NeZero p]
theorem all_maps (hp : prime p) (n : Nat) :
    ∃ L : List (MapV (Fin p)), Embeddings.index n [] L := by
  letI : Inv (Fin p) := ⟨inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨power hp⟩
  letI : Field (Fin p) := Field.mk (fun _ _ => rfl) (nontrivial hp)
    (show inv hp 0 = 0 by simp [inv]) (fun {a} e => cancel hp a e)
    (fun a => Semiring.pow_zero a) (fun a n => Semiring.pow_succ a n) (neg_power hp)
  obtain ⟨X,h⟩ := transversal_exists _ (List.mem_finRange (n:=p))
  let L := maps X n
  have v : Embeddings.index n [] L := complete X h n
  exact ⟨L,v⟩
theorem count_catalogue (hp : prime p) {n : Nat} {g : Tests} {a b : Nat}
    (t : fits n g a b) (D : List (MapV (Fin p))) (d : catalogue n g a b D) :
    fixed (Fin p) n g a b=(D.length:Int) := by
  obtain ⟨L,u⟩ := all_maps hp n
  exact placements t L u D d
theorem normalized (hp : prime p) (odd : p%2=1) {n : Nat} {g : Tests} {a b : Nat}
    (t : fits n g a b) :
    2*value (Fin p) n g=(p:Int)*((p:Int)^2-1)*fixed (Fin p) n g a b := by
  letI : Inv (Fin p) := ⟨inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨power hp⟩
  letI : Field (Fin p) := Field.mk (fun _ _ => rfl) (nontrivial hp)
    (show inv hp 0 = 0 by simp [inv]) (fun {a} e => cancel hp a e)
    (fun a => Semiring.pow_zero a) (fun a n => Semiring.pow_succ a n) (neg_power hp)
  obtain ⟨L,v⟩ := all_maps hp n
  obtain ⟨E,k,w⟩ := index_odd hp odd
  let f (x : MapV (Fin p)) (P : Mat (Fin p)) := ind (meets n g a b P x)
  have e : number n L g = total L (fun x => total E (f x)) := by
    apply eq_total
    intro x m
    by_cases r : DistinctIndex.valid n g x
    · have l := (v.1 _ m).1
      have z : Embeddings.edge (x a) (x b) := r.1 (1,a,b) t.2.2.2
      have y := w.2 _ _ (l _ t.2.1) (l _ t.2.2.1) z
      rw [ind,ite_eq_left r,←y]
      apply eq_total
      intro P _
      simp only [f,meets,r,starts,times]
      simp [ind,hit]
    · have z : total E (f x)=total E (fun _ => 0) := by
        apply eq_total
        intro P _
        simp [f,meets,r,ind]
      rw [z,entries]
      simp [ind,r]
  have j : total E (fun P => total L fun x => f x P)=
      total E (fun _ => fixed (Fin p) n g a b) :=
    eq_total _ _ _ fun P m => uniform t L v P (w.1 P m)
  rw [DistinctIndex.from_index _ _ t.1 _ v,e,swap,j,entries,←Int.mul_assoc,k.2.2]
end Pin
end
section
-- Neighbours
open Lean.Grind Cuts Embeddings Sieve Labelled Farey
open scoped Classical
namespace Neighbours
variable {R : Type} [CommRing R]
def free (a b : V R) (t : R) : V R := (b.1+t*a.1,b.2+t*a.2)
def meet (iv : R → R) (a b : V R) (t : R) : V R :=
  ((a.1+t*b.1)*iv (cross a b),(a.2+t*b.2)*iv (cross a b))
def test (k : Nat) (a b : V R) :=
  if k=0 then cross a b=0 else sign (cross a b)
noncomputable def choices (l : List R) (iv : R → R) (k : Nat) (a b : V R) : List (V R) :=
  if k=2 then l.map (free a b) else
  if cross a b=0 then [] else
  if k=0 then [meet iv a b 0] else [meet iv a b 1,meet iv a b (-1)]
theorem single (a b z : V R) (e : sign (cross a b)) (h : sign (cross a z)) :
    ∃ t, same (free a b t) z := by
  rcases e with e|e
  · rcases h with h|h
    · exact ⟨cross z b,.inl (by simp only [free,cross,Prod.ext_iff] at *;grind)⟩
    · exact ⟨-cross z b,.inr (by simp only [free,cross,Cuts.flip,Prod.ext_iff] at *;grind)⟩
  · rcases h with h|h
    · exact ⟨cross z b,.inr (by simp only [free,cross,Cuts.flip,Prod.ext_iff] at *;grind)⟩
    · exact ⟨-cross z b,.inl (by simp only [free,cross,Prod.ext_iff] at *;grind)⟩
theorem unique (a b : V R) (e : sign (cross a b)) (s t : R)
    (h : same (free a b s) (free a b t)) : s=t := by
  simp only [sign,same,free,cross,Cuts.flip,Prod.ext_iff] at *
  grind
theorem independent (a b z : V R) (live_a : a≠(0,0)) (neq : ¬same a b)
    (k : Nat) (h : test k a z) (e : sign (cross b z)) : cross a b≠0 := by
  intro w
  unfold test at h
  split at h
  · apply live_a
    simp only [sign,cross,Prod.ext_iff] at *
    grind
  · apply neq
    simp only [same,sign,cross,Cuts.flip,Prod.ext_iff] at *
    grind
theorem meet_exact (iv : R → R) (a b z : V R) (d : cross a b * iv (cross a b)=1)
    (hz : cross b z= -1) (t : R) :
    same (meet iv a b t) z ↔ t=cross a z := by
  unfold meet
  generalize iv (cross a b)=w at d ⊢
  simp only [cross,same,Cuts.flip,Prod.ext_iff] at *
  constructor
  · intro e;grind
  · intro e;left;grind
theorem once_free (l : List R) (nd : l.Nodup) (full : ∀ t : R, t ∈ l)
    (a b z : V R) (e : sign (cross a b)) (h : sign (cross a z)) :
    total (l.map (free a b)) (fun x => hit (decide (same x z)))=1 := by
  obtain ⟨s,c⟩ := single _ _ _ e h
  have y (t : R) : same (free a b t) z ↔ t=s := by
    constructor
    · intro f
      exact unique _ _ e _ _ (compose _ _ _ f (Embeddings.symm _ _ c))
    · rintro rfl;exact c
  simpa only [total,List.map_map,Function.comp_def] using
    one l nd full (fun t => same (free a b t) z) s y
theorem once_pair (two : (2:R)≠0) (l : List R) (iv : R → R)
    (inv : ∀ x, x≠0 → x*iv x=1) (a b z : V R) (live_a : a≠(0,0)) (neq : ¬same a b)
    (k : Nat) (mode : k≠2) (h : test k a z) (e : sign (cross b z)) :
    total (choices l iv k a b) (fun x => hit (decide (same x z)))=1 := by
  have nz := independent a b z live_a neq k h e
  rw [choices,ite_eq_right mode,ite_eq_right nz]
  have t : (1:R) ≠ -1 := by
    intro r
    apply two
    calc
      (2:R) = 1+1 := by grind
      _ = 0 := by rw [r];grind
  have c : ∃ w : V R, same w z ∧ cross b w= -1 ∧ test k a w := by
    rcases e with e|e
    · refine ⟨Cuts.flip z,.inr rfl,?_,?_⟩
      · simp only [Cuts.flip,cross] at *;grind
      · simp only [Cuts.flip,test,sign,cross] at *;grind
    · exact ⟨z,.inl rfl,e,h⟩
  obtain ⟨w,r,d,u⟩ := c
  have m (s : R) : same (meet iv a b s) z ↔ s=cross a w := by
    rw [←meet_exact iv _ _ _ (inv _ nz) d]
    exact ⟨fun j => compose _ _ _ j (Embeddings.symm _ _ r),fun j => compose _ _ _ j r⟩
  unfold test at u
  split
  next b =>
    rw [ite_eq_left b] at u
    simp [total,hit,m,u]
  next b =>
    rw [ite_eq_right b] at u
    rcases u with u|u
    · simp [total,hit,m,u,Ne.symm t]
    · simp [total,hit,m,u,t]
end Neighbours
end
section
-- Recipe
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours
namespace Recipe
abbrev Rule := Nat × Nat × Nat
theorem natEq : LawfulBEq Nat :=
  { rfl := fun {a} => decide_eq_true (Eq.refl a)
    eq_of_beq := fun {_ _} e => of_decide_eq_true e }
theorem clauseEq : LawfulBEq (Nat × Nat × Nat) := by
  letI := natEq
  infer_instance
def link (g : Tests) (k a b : Nat) :=
  letI := clauseEq
  decide ((k,a,b) ∈ g ∨ (k,b,a) ∈ g)
def nextRule (g : Tests) (l : List Nat) (i : Nat) : Rule :=
  let parents := l.filter (fun u => link g 1 u i || link g 0 u i)
  match parents with
  | [a] => (2,a,((l.filter fun u => link g 1 a u).headD 0))
  | a::b::_ => (if link g 1 a i then 1 else 0,a,b)
  | [] => (2,0,0)
def admissible (g : Tests) (l : List Nat) (i : Nat) (r : Rule) :=
  letI := natEq
  decide (r.2.1 ∈ l ∧ r.2.2 ∈ l ∧ r.2.1 ≠ r.2.2) &&
  (if r.1=2 then link g 1 r.2.1 i && link g 1 r.2.1 r.2.2
   else decide (r.1≤1) && link g r.1 r.2.1 i && link g 1 r.2.2 i)
def checked (n : Nat) (g : Tests) (l : List Nat) : List Nat → Bool
  | [] => letI := natEq; (List.range n).all fun u => decide (u ∈ l)
  | i::tail => letI := natEq; decide (i<n ∧ i ∉ l) && admissible g l i (nextRule g l i) &&
      checked n g (l++[i]) tail
open scoped Classical
variable {R : Type} [CommRing R]
theorem transport (g : Tests) (k a b : Nat) (e : link g k a b)
    (t : k≤1) (x : MapV R) (u : matchTests g x)
    (y z : V R) (r : same y (x a)) (s : same z (x b)) : test k y z := by
  have w : test k (x a) (x b) := by
    rcases _root_.of_decide_eq_true e with m|m
    · have v := u _ m
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl|rfl <;> simp [test] at * <;> assumption
    · have v := u _ m
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl|rfl <;> simp [test,sign,cross] at * <;> grind
  rcases r with r|r <;> rcases s with s|s <;> rw [r,s] <;>
    simp only [test,cross,sign,Cuts.flip] at * <;> grind
def near (l : List Nat) (x y : MapV R) := ∀ i ∈ l, same (x i) (y i)
noncomputable def candidates (pool : List R) (iv : R → R) (r : Rule) (x : MapV R) :=
  choices pool iv r.1 (x r.2.1) (x r.2.2)
def params (l : List R) (iv : R → R) :=
  (2:R)≠0 ∧ (∀ u, u≠0 → u*iv u=1) ∧ l.Nodup ∧ (∀ u, u ∈ l)
theorem one_step {pool : List R} {iv : R → R} (s : params pool iv)
    {n : Nat} {g : Tests} (y : MapV R) (u : live n y) (t : DistinctIndex.valid n g y)
    (l : List Nat) (i : Nat) (r : Rule) (ok : admissible g l i r)
    (within : ∀ j ∈ l, j<n) (x : MapV R) (h : near l x y) :
    total (candidates pool iv r x) (fun z => hit (decide (same z (y i))))=1 := by
  obtain ⟨k,a,b⟩ := r
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ma,mb,d⟩,w⟩ := ok
  have e := h a ma
  have f := h b mb
  have ne : ¬same (x a) (x b) := by
    intro c
    exact d (t.2 _ (within _ ma) _ (within _ mb)
      (compose _ _ _ (Embeddings.symm _ _ e) (compose _ _ _ c f)))
  have v : x a≠(0,0) := by
    intro b0
    apply u a (within _ ma)
    rcases Embeddings.symm _ _ e with r|r <;> rw [r,b0] <;> simp [Cuts.flip] <;> grind
  unfold candidates
  change total (choices pool iv k (x a) (x b)) _=1
  by_cases g2 : k=2
  · rw [ite_eq_left g2] at w
    rw [choices,ite_eq_left g2]
    simp only [Bool.and_eq_true] at w
    obtain ⟨w1,w2⟩ := w
    exact once_free pool s.2.2.1 s.2.2.2 _ _ _
      (transport g 1 _ _ w2 (by decide) _ t.1 _ _ e f)
      (transport g 1 _ _ w1 (by decide) _ t.1 _ _ e (.inl rfl))
  · rw [ite_eq_right g2] at w
    simp only [Bool.and_eq_true,decide_eq_true_eq] at w
    exact once_pair s.1 pool iv s.2.1 _ _ _ v ne k g2
      (transport g k _ _ w.1.2 w.1.1 _ t.1 _ _ e (.inl rfl))
      (transport g 1 _ _ w.2 (by decide) _ t.1 _ _ f (.inl rfl))
end Recipe
end
section
-- Arrange
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours Recipe
open scoped Classical
namespace Arrange
variable {R : Type} [CommRing R]
def writeAt (x : MapV R) (i : Nat) (z : V R) : MapV R := fun j => if i=j then z else x j
def beginAt (R : Type) [CommRing R] (a : Nat) : MapV R :=
  fun i => if i=a then bot (Pin.initial R) else top (Pin.initial R)
noncomputable def play (pool : List R) (iv : R → R) (g : Tests) (l : List Nat) :
    List Nat → MapV R → List (MapV R)
  | [], x => [x]
  | i::tail, x =>
    (candidates pool iv (nextRule g l i) x).flatMap fun z =>
      play pool iv g (l++[i]) tail (writeAt x i z)
noncomputable def keep (pool : List R) (iv : R → R) (n : Nat) (g : Tests)
    (a b : Nat) (tail : List Nat) :=
  (play pool iv g [a,b] tail (beginAt R a)).filter fun x =>
    decide (live n x ∧ Pin.meets n g a b (Pin.initial R) x)
theorem update (l : List Nat) (i : Nat) (m : i ∉ l) (x y : MapV R) (z : V R) :
    near (l++[i]) (writeAt x i z) y ↔ near l x y ∧ same z (y i) := by
  have e (j : Nat) (r : j ∈ l) : writeAt x i z j = x j :=
    ite_eq_right (by intro t;exact m (t.symm ▸ r))
  constructor
  · intro h
    refine ⟨fun j r => ?_,?_⟩
    · rw [←e j r]
      exact h _ (List.mem_append_left _ r)
    simpa [writeAt] using h i (by simp)
  · rintro ⟨h,w⟩ j r
    rcases List.mem_append.mp r with b|b
    · rw [e j b];exact h _ b
    have t := List.mem_singleton.mp b
    simpa [writeAt,t] using w
theorem trace {pool : List R} {iv : R → R} (s : params pool iv) {n : Nat} {g : Tests}
    (y : MapV R) (u : live n y) (t : DistinctIndex.valid n g y)
    (l tail : List Nat) (ok : checked n g l tail) (within : ∀ j ∈ l, j<n) (x : MapV R) :
    total (play pool iv g l tail x) (fun w => hit (decide (alike n w y))) =
      hit (decide (near l x y)) := by
  induction tail generalizing l x with
  | nil =>
    simp only [checked,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
    have e : alike n x y ↔ near l x y :=
      ⟨fun c j r => c j (within _ r),fun c j r => c j (ok _ r)⟩
    simp [play,total,e]
  | cons i tail ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨k,d⟩,e⟩,f⟩ := ok
    have v : ∀ j ∈ l++[i], j<n := by
      intro j m
      rcases List.mem_append.mp m with r|r
      · exact within _ r
      rw [List.mem_singleton.mp r]
      exact k
    rw [play,Mobius.flat_total]
    simp only [ih _ f v,update l i d]
    by_cases q : near l x y
    · simp only [q,true_and,decide_true]
      exact one_step s y u t l i _ e within x q
    · simp [q,entries,hit]
theorem restrict (n : Nat) (g : Tests) (a b : Nat) (t : Pin.fits n g a b)
    (y : MapV R) (u : live n y) (r : Pin.meets n g a b (Pin.initial R) y)
    (L : List (MapV R)) :
    total (L.filter fun x => decide (live n x ∧ Pin.meets n g a b (Pin.initial R) x))
      (fun x => hit (decide (alike n x y))) =
    total L (fun x => hit (decide (alike n x y))) := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    by_cases f : live n x ∧ Pin.meets n g a b (Pin.initial R) x
    · simpa [List.filter,f,total] using congrArg (fun m => hit (decide (alike n x y))+m) ih
    have d : ¬alike n x y := by
      intro z
      apply f
      refine ⟨?_,(Pin.equivalent t _ _ _ z).mpr r⟩
      intro i h e
      apply u i h
      rcases Embeddings.symm _ _ (z i h) with c|c <;> rw [c,e] <;> simp [Cuts.flip] <;> grind
    simpa [List.filter,f,total,hit,d] using ih
theorem complete {pool : List R} {iv : R → R} (s : params pool iv)
    {n : Nat} {g : Tests} {a b : Nat} {tail : List Nat} (t : Pin.fits n g a b)
    (d : a≠b) (steps : checked n g [a,b] tail) :
    Pin.catalogue n g a b (keep pool iv n g a b tail) := by
  constructor
  · intro x m
    exact _root_.of_decide_eq_true (List.mem_filter.mp m).2
  intro y u w
  have h : near [a,b] (beginAt R a) y := by
    have e := Embeddings.symm _ _ w.2.1
    have f := w.2.2
    simp only [near,List.forall_mem_cons,List.not_mem_nil]
    simp [beginAt,Ne.symm d,e,f]
  have v : ∀ j ∈ [a,b], j<n := by
    simp [t.2.1,t.2.2.1]
  rw [keep,restrict _ _ _ _ t _ u w,trace s _ u w.1 _ _ steps v]
  simp [h,hit]
end Arrange
end
section
-- Strings
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex Neighbours Recipe Arrange
open scoped Classical
namespace Strings
abbrev Op := Nat × Rule
def plan (g : Tests) (l : List Nat) : List Nat → List Op
  | [] => []
  | i::t => (i,nextRule g l i)::plan g (l++[i]) t
def slots : List Op → Nat
  | [] => 0
  | (_,k,_,_)::t => (if k=2 then 1 else 0)+slots t
def codes : List Op → List (List Nat)
  | [] => [[]]
  | (_,k,_,_)::t =>
    let r := codes t
    if k=2 ∨ k=0 then r.map (0::·) else r.map (0::·) ++ r.map (1::·)
variable {R : Type} [CommRing R]
def inputs (pool : List R) (ops : List Op) := if slots ops=0 then [0] else pool
noncomputable def run (iv : R → R) (f : MapV R → Int) (z : R) :
    List Op → MapV R → List Nat → Int
  | [], x, [] => f x
  | (i,k,a,b)::q, x, h::t =>
    if k=2 then run iv f z q (writeAt x i (free (x a) (x b) z)) t else
    if cross (x a) (x b)=0 then 0 else
    let c := if k=0 then (0:R) else if h=0 then 1 else -1
    run iv f z q (writeAt x i (meet iv (x a) (x b) c)) t
  | _, _, _ => 0
noncomputable def layer (iv : R → R) (f : MapV R → Int) (q : List Op) (x : MapV R) (z : R) :=
  total (codes q) (run iv f z q x)
theorem branch (iv : R → R) (f : MapV R → Int) (i k a b : Nat)
    (q : List Op) (x : MapV R) (z : R) :
    layer iv f ((i,k,a,b)::q) x z =
    if k=2 then layer iv f q (writeAt x i (free (x a) (x b) z)) z else
    if cross (x a) (x b)=0 then 0 else
    if k=0 then layer iv f q (writeAt x i (meet iv (x a) (x b) 0)) z else
      layer iv f q (writeAt x i (meet iv (x a) (x b) 1)) z+
      layer iv f q (writeAt x i (meet iv (x a) (x b) (-1))) z := by
  have empty : ((codes q).map (fun _ => (0:Int))).sum=0 := by
    change total (codes q) (fun _ => 0)=0
    rw [entries,Int.mul_zero]
  by_cases h : k=2
  · simp [layer,codes,total,h,List.map_map,Function.comp_def,run]
  by_cases e : k=0 <;> by_cases d : cross (x a) (x b)=0 <;>
    simp [layer,codes,total,h,e,d,List.map_map,Function.comp_def,run,empty]
theorem unused (iv : R → R) (f : MapV R → Int) (q : List Op) (h : slots q=0)
    (x : MapV R) (z : R) : layer iv f q x z=layer iv f q x 0 := by
  induction q generalizing x with
  | nil => rfl
  | cons u q ih =>
    obtain ⟨i,k,a,b⟩ := u
    rw [slots] at h
    have w : k≠2 := by intro e;rw [ite_eq_left e] at h;omega
    have s : slots q=0 := by omega
    rw [branch,branch,ite_eq_right w,ite_eq_right w]
    simp only [ih s]
theorem tally (pool : List R) (iv : R → R) (f : MapV R → Int) (g : Tests) (l tail : List Nat)
    (x : MapV R) (h : slots (plan g l tail)≤1) :
    total (inputs pool (plan g l tail)) (layer iv f (plan g l tail) x)=
      total (play pool iv g l tail x) f := by
  induction tail generalizing l x with
  | nil => simp [inputs,slots,plan,layer,codes,total,run,play]
  | cons i t ih =>
    obtain ⟨k,a,b,e⟩ : ∃ k a b, nextRule g l i=(k,a,b) := ⟨_,_,_,rfl⟩
    let q := plan g (l++[i]) t
    rw [plan,e,slots] at h
    have u : slots q≤1 := by unfold q;omega
    have recu (y : MapV R) := ih (l++[i]) y u
    rw [play,Mobius.flat_total,plan,e,candidates]
    change total (inputs pool ((i,k,a,b)::q)) (layer iv f ((i,k,a,b)::q) x) =
      total (choices pool iv k (x a) (x b)) (fun z => total (play pool iv g (l++[i]) t (writeAt x i z)) f)
    by_cases j : k=2
    · have d : slots q=0 := by rw [ite_eq_left j] at h;unfold q;omega
      have sub (z : V R) : total (play pool iv g (l++[i]) t (writeAt x i z)) f =
          layer iv f q (writeAt x i z) 0 := by
        rw [←recu]
        change total (inputs pool q) _=_
        simp [inputs,d,total];rfl
      have y : inputs pool ((i,k,a,b)::q)=pool := by simp [inputs,slots,j,d]
      rw [y,choices,ite_eq_left j]
      simp only [sub]
      simp only [total,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro z _
      rw [branch,ite_eq_left j,unused iv f q d]
    have y : inputs pool ((i,k,a,b)::q)=inputs pool q := by simp [inputs,slots,j]
    rw [y,choices,ite_eq_right j]
    have w : layer iv f ((i,k,a,b)::q) x = _ := funext (branch iv f i k a b q x)
    rw [w]
    simp only [ite_eq_right j]
    by_cases d : cross (x a) (x b)=0
    · simp only [ite_eq_left d,entries,Int.mul_zero];rfl
    rw [ite_eq_right d]
    simp only [ite_eq_right d]
    by_cases v : k=0
    · simp only [ite_eq_left v]
      rw [recu]
      simp [total]
    simp only [ite_eq_right v,plus]
    rw [recu,recu]
    simp [total]
end Strings
end
section
-- Schedules
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation
open scoped Classical
namespace Schedules
abbrev Spec := Nat × Tests × Nat × Nat × List Nat
def guide (d : Spec) := plan d.2.1 [d.2.2.1,d.2.2.2.1] d.2.2.2.2
def sheet : List Spec := [
  (4,(decode [101,102,103,112,113,123]),0,1,[2,3]),
  (6,(decode [1,102,103,114,115,123,124,135,145]),0,2,[3,4,5,1]),
  (6,(decode [1,102,104,113,115,124,125,134,135,145]),0,2,[4,5,3,1]),
  (6,(decode [101,102,103,112,114,125,134,135,145]),0,1,[2,3,4,5]),
  (6,(decode [101,102,105,113,115,124,125,134,135,145]),0,1,[5,2,3,4]),
  (7,(decode [101,102,103,112,114,126,135,136,145,146,156]),0,1,[2,3,6,4,5]),
  (7,(decode [101,102,103,112,116,126,134,135,145,146,156]),0,1,[2,6,3,4,5]),
  (7,(decode [101,102,103,114,115,124,126,135,136,145,146,156]),1,4,[5,6,2,0,3]),
  (7,(decode [101,102,103,114,115,124,126,135,136,146,156]),0,1,[2,4,6,3,5]),
  (7,(decode [101,102,104,112,115,126,134,135,136,145,146,156]),0,1,[2,4,5,6,3]),
  (7,(decode [101,102,104,113,115,124,126,135,136,145,146,156]),0,2,[4,6,5,1,3]),
  (7,(decode [101,102,106,113,116,124,126,135,136,145,146,156]),0,1,[6,2,3,4,5])]
def proper (d : Spec) :=
  letI := Recipe.clauseEq
  let (n,g,a,b,u) := d
  bounded n g && decide (a<n ∧ b<n ∧ (1,a,b) ∈ g ∧ a≠b) &&
    checked n g [a,b] u && decide (slots (guide d)≤1)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem verified : sheet.all proper = true := by decide +kernel
theorem instructions : sheet.map guide = [
  [(2,1,0,1),(3,1,0,1)],
  [(3,1,0,2),(4,2,2,0),(5,1,3,4),(1,0,0,4)],
  [(4,1,0,2),(5,1,2,4),(3,1,4,5),(1,0,0,5)],
  [(2,1,0,1),(3,2,0,1),(4,1,1,3),(5,1,2,3)],
  [(5,1,0,1),(2,1,0,5),(3,1,1,5),(4,1,5,2)],
  [(2,1,0,1),(3,2,0,1),(6,1,2,3),(4,1,1,6),(5,1,3,6)],
  [(2,1,0,1),(6,1,1,2),(3,2,0,1),(4,1,6,3),(5,1,6,3)],
  [(5,1,1,4),(6,1,4,5),(2,1,4,6),(0,1,1,2),(3,1,5,6)],
  [(2,2,0,1),(4,1,1,2),(6,1,2,4),(3,1,0,6),(5,1,1,6)],
  [(2,1,0,1),(4,2,0,1),(5,1,1,4),(6,1,2,4),(3,1,4,5)],
  [(4,1,0,2),(6,1,2,4),(5,1,4,6),(1,1,0,5),(3,1,6,5)],
  [(6,1,0,1),(2,1,0,6),(3,1,1,6),(4,1,6,2),(5,1,6,3)]] := by decide +kernel
theorem counts : sheet.map (fun d => (codes (guide d)).length) =
      [4,4,8,8,16,16,16,32,16,16,32,32] ∧
    (sheet.map (fun d => (codes (guide d)).length)).sum=200 ∧
    sheet.all (fun d => decide (codes (guide d)).Nodup)=true := by decide +kernel
variable {p : Nat} [NeZero p]
noncomputable def check (d : Spec) (x : MapV (Fin p)) :=
  hit (decide (live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial (Fin p)) x))
noncomputable def weight (hp : prime p) (d : Spec) (bits : List Nat) :=
  total (inputs (List.finRange p) (guide d)) fun z =>
    run (inv hp) (check d) z (guide d) (beginAt (Fin p) d.2.2.1) bits
theorem parameters (hp : prime p) (odd : p%2=1) : params (List.finRange p) (inv hp) := by
  have z : (2:Fin p)≠0 := by
    intro e
    have t := congrArg Fin.val e
    change 2%p=0 at t
    have := hp.1
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  exact ⟨z,fun _ h => Residues.cancel hp _ h,List.nodup_finRange _,List.mem_finRange⟩
theorem certify (hp : prime p) (odd : p%2=1) (d : Spec) (h : proper d) :
    Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 =
      total (codes (guide d)) (weight hp d) := by
  obtain ⟨n,g,a,b,u⟩ := d
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨x,y,z,t,r⟩,ok⟩,m⟩ := h
  have v : Pin.fits n g a b := ⟨x,y,z,t⟩
  have cat := Arrange.complete (parameters hp odd) v r ok
  rw [Pin.count_catalogue hp v _ cat,Arrange.keep,Labelled.mass]
  change total (play _ _ _ _ _ _) (check (p:=p) (n,g,a,b,u))=_
  rw [←tally _ _ _ g [a,b] u _ m]
  unfold layer
  rw [swap]
  rfl
theorem paper (hp : prime p) (odd : p%2=1) :
    ∀ d ∈ sheet, Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 =
      total (codes (guide d)) (weight hp d) := by
  intro d m
  exact certify hp odd d (List.all_eq_true.mp verified d m)
end Schedules
end
section
-- Signs
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation
namespace Signs
def side (a j h : Nat) := if h=0 then (a,j) else (j,a)
def conflict (D : Graph) (a b h j : Nat) :=
  decide ((side a j h ∈ D ∧ (j,b) ∈ D) ∨ ((side a j h).swap ∈ D ∧ (b,j) ∈ D))
def clearStep (l : List Nat) (D : Graph) (k a b h : Nat) :=
  if k=2 ∨ k=0 then true else l.all (fun j => !conflict D a b h j)
def extend (D : Graph) (i k a b h : Nat) :=
  if k=2 then
    if (a,b) ∈ D then (a,i)::D else if (b,a) ∈ D then (i,a)::D else D
  else if k=0 then D else side a i h::(i,b)::D
def safe (l : List Nat) (D : Graph) : List Op → List Nat → Bool
  | [], [] => true
  | (i,k,a,b)::q,h::t =>
    clearStep l D k a b h && safe (l++[i]) (extend D i k a b h) q t
  | _,_ => false
variable {R : Type} [CommRing R]
def tracks (l : List Nat) (D : Graph) (x : MapV R) :=
  ∀ e ∈ D, e.1 ∈ l ∧ e.2 ∈ l ∧ cross (x e.1) (x e.2)=1
def separated (l : List Nat) (x : MapV R) :=
  ∀ i ∈ l, ∀ j ∈ l, same (x i) (x j) → i=j
def turn (R : Type) [CommRing R] (h : Nat) : R := if h=0 then 1 else -1
omit [CommRing R] in
theorem old (l : List Nat) (i : Nat) (m : i ∉ l) (x : MapV R) (z : V R)
    (j : Nat) (t : j ∈ l) : writeAt x i z j=x j :=
  ite_eq_right (by intro e;exact m (e.symm ▸ t))
theorem before (l : List Nat) (i : Nat) (m : i ∉ l) (x : MapV R) (z : V R)
    (u : separated (l++[i]) (writeAt x i z)) : separated l x := by
  intro a r b s w
  apply u a (List.mem_append_left _ r) b (List.mem_append_left _ s)
  rw [old _ _ m _ _ _ r,old _ _ m _ _ _ s]
  exact w
theorem carry {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x)
    {i : Nat} (m : i ∉ l) (z : V R) : tracks (l++[i]) D (writeAt x i z) := by
  intro e r
  obtain ⟨a,b,c⟩ := u _ r
  exact ⟨List.mem_append_left _ a,List.mem_append_left _ b,by rw [old _ _ m _ _ _ a,old _ _ m _ _ _ b,c]⟩
theorem addFree {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x)
    {i : Nat} (m : i ∉ l) (a b h : Nat) (z : R) :
    tracks (l++[i]) (extend D i 2 a b h) (writeAt x i (free (x a) (x b) z)) := by
  have r := carry u m (free (x a) (x b) z)
  unfold extend
  rw [ite_eq_left rfl]
  split
  next e =>
    obtain ⟨ma,_,eq⟩ := u (a,b) e
    simp only [tracks,List.forall_mem_cons]
    refine ⟨⟨List.mem_append_left _ ma,by simp,?_⟩,r⟩
    rw [old _ _ m _ _ _ ma]
    simp only [writeAt,ite_true,free,cross] at *
    grind
  split
  next e =>
    obtain ⟨_,ma,eq⟩ := u (b,a) e
    simp only [tracks,List.forall_mem_cons]
    refine ⟨⟨by simp,List.mem_append_left _ ma,?_⟩,r⟩
    rw [old _ _ m _ _ _ ma]
    simp only [writeAt,ite_true,free,cross] at *
    grind
  exact r
theorem addPair {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x)
    {i : Nat} (m : i ∉ l) (k a b h : Nat) (e : k≠2)
    (ma : a ∈ l) (mb : b ∈ l) (iv : R → R) (d : cross (x a) (x b)*iv (cross (x a) (x b))=1) :
    tracks (l++[i]) (extend D i k a b h)
      (writeAt x i (meet iv (x a) (x b) (if k=0 then 0 else turn R h))) := by
  rw [extend,ite_eq_right e]
  by_cases f : k=0
  · rw [ite_eq_left f];exact carry u m _
  rw [ite_eq_right f,ite_eq_right f]
  simp only [tracks,List.forall_mem_cons]
  refine ⟨?_,⟨by simp,List.mem_append_left _ mb,?_⟩,carry u m _⟩
  · have w := List.mem_append_left [i] ma
    have aeq := old l i m x (meet iv (x a) (x b) (turn R h)) a ma
    unfold side
    split
    · refine ⟨w,by simp,?_⟩
      rw [aeq]
      simp only [writeAt,ite_true,meet,turn,cross] at *
      grind
    · refine ⟨by simp,w,?_⟩
      rw [aeq]
      simp only [writeAt,ite_true,meet,turn,cross] at *
      grind
  rw [old _ _ m _ _ _ mb]
  simp only [writeAt,ite_true,meet,cross] at *
  grind
theorem unsafeRepeat {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x)
    (a b h j : Nat) (iv : R → R) (d : cross (x a) (x b)*iv (cross (x a) (x b))=1)
    (v : conflict D a b h j) :
    same (meet iv (x a) (x b) (turn R h)) (x j) := by
  rcases _root_.of_decide_eq_true v with c|c
  · have e := (u _ c.1).2.2
    have f := (u _ c.2).2.2
    apply Or.inl
    by_cases r : h=0 <;> simp [turn,side,r,meet,cross,Prod.ext_iff] at e f d ⊢ <;> grind
  · have e := (u _ c.1).2.2
    have f := (u _ c.2).2.2
    apply Or.inr
    by_cases r : h=0 <;> simp [turn,side,r,meet,cross,Cuts.flip,Prod.ext_iff] at e f d ⊢ <;> grind
theorem pass {l : List Nat} {D : Graph} {x : MapV R} (u : tracks l D x)
    {i : Nat} (m : i ∉ l) (k a b h : Nat) (iv : R → R)
    (d : cross (x a) (x b)*iv (cross (x a) (x b))=1)
    (v : separated (l++[i]) (writeAt x i (meet iv (x a) (x b) (if k=0 then 0 else turn R h)))) :
    clearStep l D k a b h := by
  unfold clearStep
  split
  · rfl
  next e =>
    have f : k≠0 := fun t => e (.inr t)
    rw [ite_eq_right f] at v
    apply List.all_eq_true.mpr
    intro j w
    have no : ¬conflict D a b h j := by
      intro q
      have e := unsafeRepeat u a b h j iv d q
      have r := v i (by simp) j (List.mem_append_left _ w)
      rw [old _ _ m _ _ _ w] at r
      have t : i=j := r (by simpa only [writeAt,ite_true] using e)
      exact m (t.symm ▸ w)
    simp [no]
end Signs
end
section
-- Prune
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation Signs Schedules
open scoped Classical
namespace Prune
variable {p : Nat} [NeZero p]
theorem survives (hp : prime p) (d : Spec) (l u : List Nat)
    (v : checked d.1 d.2.1 l u) (bounds : ∀ j ∈ l, j<d.1)
    (x : MapV (Fin p)) (D : Graph) (known : tracks l D x) (bits : List Nat) (z : Fin p)
    (r : Strings.run (inv hp) (Schedules.check d) z (plan d.2.1 l u) x bits≠0) :
    safe l D (plan d.2.1 l u) bits ∧ separated l x := by
  induction u generalizing l x D bits with
  | nil =>
    cases bits with
    | cons h t => simp [plan,Strings.run] at r
    | nil =>
      simp only [plan,Strings.run,Schedules.check,hit,decide_eq_true_eq] at r
      have y : live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial (Fin p)) x := by
        by_cases a : live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial (Fin p)) x
        · exact a
        simp [a] at r
      exact ⟨rfl,fun i a j b => y.2.1.2 i (bounds i a) j (bounds j b)⟩
  | cons i tail ih =>
    cases bits with
    | nil => simp [plan,Strings.run] at r
    | cons h t =>
      obtain ⟨k,a,b,e⟩ : ∃ k a b, nextRule d.2.1 l i=(k,a,b) := ⟨_,_,_,rfl⟩
      simp only [checked,e,admissible,Bool.and_eq_true,decide_eq_true_eq] at v
      obtain ⟨⟨⟨sz,m⟩,⟨ma,mb,_⟩,_⟩,ok⟩ := v
      have w : ∀ j ∈ l++[i], j<d.1 := by
        intro j g
        rcases List.mem_append.mp g with h|h
        · exact bounds _ h
        rw [List.mem_singleton.mp h];exact sz
      rw [plan,e,Strings.run] at r
      rw [plan,e,safe,Bool.and_eq_true]
      by_cases f : k=2
      · subst k
        rw [ite_eq_left rfl] at r
        obtain ⟨s,j⟩ := ih _ ok w _ _ (addFree known m a b h z) t r
        exact ⟨⟨by simp [clearStep],s⟩,before _ _ m _ _ j⟩
      rw [ite_eq_right f] at r
      have nz : cross (x a) (x b)≠0 := by intro q;rw [ite_eq_left q] at r;exact r rfl
      rw [ite_eq_right nz] at r
      have c := Residues.cancel hp _ nz
      obtain ⟨s,j⟩ := ih _ ok w _ _ (addPair known m k a b h f ma mb (inv hp) c) t r
      exact ⟨⟨pass known m _ _ _ _ _ c j,s⟩,before _ _ m _ _ j⟩
def kept (d : Spec) := (codes (guide d)).filter <|
  safe [d.2.2.1,d.2.2.2.1] [(d.2.2.1,d.2.2.2.1)] (guide d)
theorem excluded (hp : prime p) (d : Spec) (v : proper d) (bits : List Nat)
    (bad : ¬safe [d.2.2.1,d.2.2.2.1] [(d.2.2.1,d.2.2.2.1)] (guide d) bits) :
    weight hp d bits=0 := by
  have s (z : Fin p) : Strings.run (inv hp) (Schedules.check d) z (guide d)
      (beginAt (Fin p) d.2.2.1) bits=0 := by
    apply Classical.byContradiction
    intro h
    apply bad
    simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at v
    have neq := v.1.1.2.2.2.2
    have t : tracks [d.2.2.1,d.2.2.2.1] [(d.2.2.1,d.2.2.2.1)] (beginAt (Fin p) d.2.2.1) := by
      simp [tracks,beginAt,Ne.symm neq,Pin.initial,top,bot,cross]
      <;> grind
    have m : ∀ i ∈ [d.2.2.1,d.2.2.2.1], i<d.1 := by simp [v.1.1.2.1,v.1.1.2.2.1]
    exact (survives hp d _ _ v.1.2 m _ _ t bits z h).1
  simp only [weight,s,entries,Int.mul_zero]
theorem omit_zero {T : Type} (l : List T) (f : T → Int) (b : T → Bool)
    (z : ∀ t, ¬b t → f t=0) : total l f=total (l.filter b) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : b a
    · simp [List.filter,total,h] at *;omega
    · have y := z a h
      simp [List.filter,total,h,y] at *;omega
theorem count (hp : prime p) (odd : p%2=1) (d : Spec) (m : d ∈ sheet) :
    Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total (kept d) (weight hp d) := by
  rw [paper hp odd d m,kept]
  exact omit_zero _ _ _ (excluded hp d (List.all_eq_true.mp verified d m))
end Prune
end
section
-- Thirty
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Residues Computation Signs Schedules Prune
namespace Thirty
def rows : List (List (List Nat)) := [
  [[0,1],[1,0]],
  [[0,0,0,0],[1,0,0,0]],
  [[0,0,1,0],[1,1,0,0]],
  [[0,0,0,0],[1,0,0,1]],
  [[0,0,0,0],[1,0,1,1]],
  [[0,0,0,0,0],[0,0,0,0,1],[1,0,1,1,0],[1,0,1,1,1]],
  [[0,0,0,0,1],[0,0,0,1,0],[1,1,0,0,1],[1,1,0,1,0]],
  [[0,0,1,0,1],[1,1,1,0,0]],
  [[0,0,0,1,0],[0,0,1,0,0]],
  [[0,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0],[1,0,0,1,1]],
  [[0,0,1,0,0],[1,1,0,0,1]],
  [[0,0,0,0,1],[1,0,1,1,0]]]
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
theorem retained : sheet.map kept=rows := by decide +kernel
theorem shape : rows.length=12 ∧ rows.flatten.length=30 ∧
    rows.all (fun r => decide r.Nodup)=true := by decide +kernel
theorem member {d : Spec} {r : List (List Nat)} (m : (d,r) ∈ sheet.zip rows) :
    d ∈ sheet ∧ r=kept d := by
  rw [←retained] at m
  have a (l : List Spec) (t : (d,r) ∈ l.zip (l.map kept)) : d ∈ l ∧ r=kept d := by
    induction l with
    | nil => simp at t
    | cons x l ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at t
      rcases t with ⟨b,c⟩|v
      · subst x;exact ⟨.head _,c⟩
      · exact ⟨.tail _ (ih v).1,(ih v).2⟩
  exact a _ m
theorem paper_rows {p : Nat} [NeZero p] (hp : prime p) (odd : p%2=1) :
    sheet.length=12 ∧ rows.length=12 ∧ rows.flatten.length=30 ∧
    (sheet.map (fun d => (codes (guide d)).length)).sum=200 ∧
    ∀ d r, (d,r) ∈ sheet.zip rows →
      Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total r (weight hp d) := by
  refine ⟨rfl,shape.1,shape.2.1,counts.2.1,?_⟩
  intro d r m
  obtain ⟨a,b⟩ := member m
  rw [b]
  exact Prune.count hp odd _ a
end Thirty
end
section
-- Polys
open Lean.Grind
namespace Polys
abbrev P := List Int
def attach (a : Int) (u : P) : P :=
  if a=0 ∧ u=[] then [] else a::u
def plus : P → P → P
  | [],v => v
  | u,[] => u
  | a::u,b::v => attach (a+b) (plus u v)
def times (a : Int) : P → P
  | [] => []
  | b::v => attach (a*b) (times a v)
def prod : P → P → P
  | [],_ => []
  | a::u,v => plus (times a v) (attach 0 (prod u v))
def diff (u v : P) := plus u (times (-1) v)
variable {R : Type} [CommRing R]
def atX (x : R) : P → R
  | [] => 0
  | a::u => @Int.cast R Ring.intCast a + x * atX x u
theorem head (x : R) (a : Int) (u : P) :
    atX x (attach a u) = @Int.cast R Ring.intCast a + x * atX x u := by
  unfold attach
  split
  · rename_i h
    rw [h.1,h.2,atX,Ring.intCast_zero]
    grind
  · rfl
theorem add (x : R) (u v : P) :
    atX x (plus u v)=atX x u + atX x v := by
  induction u generalizing v with
  | nil => rw [plus,atX];grind
  | cons a u ih =>
    cases v with
    | nil => rw [plus,atX] <;> grind
    | cons b v =>
      rw [plus,head,ih,atX,atX,Ring.intCast_add]
      grind
theorem scale (x : R) (a : Int) (u : P) :
    atX x (times a u)=@Int.cast R Ring.intCast a * atX x u := by
  induction u with
  | nil => rw [times,atX];grind
  | cons b u ih =>
    rw [times,head,ih,atX,Ring.intCast_mul]
    grind
theorem mul (x : R) (u v : P) :
    atX x (prod u v)=atX x u * atX x v := by
  induction u with
  | nil => rw [prod,atX];grind
  | cons a u ih =>
    rw [prod,add,scale,head,ih,atX,Ring.intCast_zero]
    grind
theorem sub (x : R) (u v : P) :
    atX x (diff u v)=atX x u - atX x v := by
  rw [diff,add,scale,Ring.intCast_neg,Ring.intCast_one]
  grind
theorem constants (x : R) :
    atX x [1]=1 ∧ atX x [0,1]=x ∧ atX x [-1]= -1 := by
  simp only [atX,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero]
  grind
end Polys
end
section
-- Triples
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys
namespace Triples
abbrev T := P × P × P
abbrev Grid := Nat → T
def X (u : T) := u.1
def Y (u : T) := u.2.1
def D (u : T) := u.2.2
def det (u v : T) := diff (prod (X u) (Y v)) (prod (Y u) (X v))
def line (a b : T) (t d : P) : T :=
  (plus (prod (X a) (D b)) (prod (prod t (X b)) (D a)),
   plus (prod (Y a) (D b)) (prod (prod t (Y b)) (D a)),d)
def singleStep (a b : T) := line b a [0,1] (prod (D b) (D a))
def coeff (k h : Nat) : P := if k=0 then [] else if h=0 then [1] else [-1]
def pairStep (a b : T) (k h : Nat) := line a b (coeff k h) (det a b)
def initial (a : Nat) : Grid :=
  fun i => if i=a then ([1],[],[1]) else ([],[1],[1])
def write (u : Grid) (i : Nat) (w : T) : Grid := fun j => if i=j then w else u j
variable {p : Nat} [NeZero p]
def represents (z : Fin p) (u : T) (a : V (Fin p)) :=
  atX z (D u)≠0 ∧ atX z (X u)=a.1*atX z (D u) ∧ atX z (Y u)=a.2*atX z (D u)
def matchesAt (z : Fin p) (u : Grid) (x : MapV (Fin p)) :=
  ∀ i, represents z (u i) (x i)
theorem origin (a : Nat) (z : Fin p) (hp : prime p) :
    matchesAt z (initial a) (beginAt (Fin p) a) := by
  intro i
  have t := (constants z).1
  have r := Residues.nontrivial hp
  by_cases e : i=a <;>
    simp only [initial,beginAt,Pin.initial,e,bot,top,ite_true,ite_false,represents,X,Y,D,t] <;>
    simp only [atX] <;> grind
theorem overwrite {z : Fin p} {u : Grid} {x : MapV (Fin p)} (m : matchesAt z u x)
    (i : Nat) {w : T} {v : V (Fin p)} (e : represents z w v) :
    matchesAt z (write u i w) (writeAt x i v) := by
  intro j
  by_cases h : i=j <;> simp [write,writeAt,h,e,m j]
theorem nozero (hp : prime p) (x y : Fin p) : x*y=0 ↔ x=0 ∨ y=0 := by
  constructor
  · intro e
    by_cases h : x=0
    · exact Or.inl h
    have := Residues.cancel hp _ h
    right
    grind
  · rintro (rfl|rfl) <;> grind
variable {z : Fin p} {u v : T} {a b : V (Fin p)}
theorem area (r : represents z u a) (s : represents z v b) :
    atX z (det u v)=cross a b * (atX z (D u)*atX z (D v)) := by
  rw [det,Polys.sub,Polys.mul,Polys.mul,r.2.1,r.2.2,s.2.1,s.2.2,cross]
  grind
theorem nonzero (hp : prime p) (r : represents z u a) (s : represents z v b) :
    atX z (det u v)=0 ↔ cross a b=0 := by
  rw [area r s,nozero hp,nozero hp]
  simp [r.1,s.1]
theorem freeStep (hp : prime p) (r : represents z u a) (s : represents z v b) :
    represents z (singleStep u v) (free a b z) := by
  have nz : atX z (D v)*atX z (D u)≠0 := by simp [nozero hp,s.1,r.1]
  simp only [represents,singleStep,line,X,Y,D,free,Polys.add,Polys.mul,(constants z).2.1] at *
  grind
theorem twoStep (hp : prime p) (r : represents z u a) (s : represents z v b)
    (k h : Nat) (e : cross a b≠0) :
    represents z (pairStep u v k h) (meet (inv hp) a b (atX z (coeff k h))) := by
  have nz : atX z (det u v)≠0 := mt (nonzero hp r s).mp e
  have c := Residues.cancel hp _ e
  have ar := area r s
  simp only [represents,pairStep,line,X,Y,D,meet,Polys.add,Polys.mul] at *
  grind
theorem choice (k h : Nat) (x : Fin p) :
    atX x (coeff k h) = if k=0 then (0:Fin p) else if h=0 then 1 else -1 := by
  unfold coeff
  split
  · rfl
  split
  · exact (constants x).1
  · exact (constants x).2.2
end Triples
end
section
-- Bans
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys Triples
namespace Bans
abbrev Groups := List (List P)
abbrev System := List P × Groups
def bothSigns (w v : T) : Groups :=
  [[plus (prod (X w) (D v)) (prod (X v) (D w)),
    plus (prod (Y w) (D v)) (prod (Y v) (D w))],
   [diff (prod (X w) (D v)) (prod (X v) (D w)),
    diff (prod (Y w) (D v)) (prod (Y v) (D w))]]
def block (w : T) (l : List Nat) (u : Grid) : Groups :=
  [D w] :: l.flatMap (fun j => bothSigns w (u j))
def prepend (w : T) (l : List Nat) (u : Grid) (s : System) : System :=
  (s.1,block w l u ++ s.2)
variable {p : Nat} [NeZero p]
def avoids (z : Fin p) (b : Groups) :=
  ∀ row ∈ b, ∃ f ∈ row, atX z f ≠ 0
def accepts (z : Fin p) (s : System) :=
  (∀ e ∈ s.1, atX z e=0) ∧ avoids z s.2
variable {z : Fin p} {w v : T} {a b : V (Fin p)}
theorem pairs (hp : prime p) (r : represents z w a) (s : represents z v b) :
    avoids z (bothSigns w v) ↔ ¬ same a b := by
  have e := Residues.cancel hp _ r.1
  have h := Residues.cancel hp _ s.1
  simp [avoids,bothSigns,Polys.add,Polys.mul,Polys.sub,r.2.1,r.2.2,s.2.1,s.2.2,
    same,Cuts.flip,Prod.ext_iff]
  grind
theorem prefixRows (w : T) (l : List Nat) (u : Grid) (s : System) :
    accepts z (prepend w l u s) ↔ atX z (D w)≠0 ∧
    (∀ j ∈ l, avoids z (bothSigns w (u j))) ∧ accepts z s := by
  simp [accepts,avoids,prepend,block,List.mem_flatMap]
  constructor
  · rintro ⟨eq,nz,t⟩
    exact ⟨nz,fun j m a h => t a (.inl ⟨j,m,h⟩),eq,fun a h => t a (.inr h)⟩
  · rintro ⟨nz,t,eq,h⟩
    refine ⟨eq,nz,?_⟩
    rintro a (⟨j,m,b⟩|w')
    · exact t j m a b
    · exact h a w'
theorem apart (l : List Nat) (i : Nat) (fresh : i ∉ l) (x : MapV (Fin p)) (a : V (Fin p)) :
    separated (l++[i]) (writeAt x i a) ↔
    separated l x ∧ (∀ j ∈ l, ¬same a (x j)) := by
  have stay (j : Nat) (m : j ∈ l) := Signs.old l i fresh x a j m
  constructor
  · intro h
    refine ⟨before _ _ fresh _ _ h,?_⟩
    intro j m e
    have k := h i (by simp) j (List.mem_append_left _ m)
    rw [stay j m,show writeAt x i a i=a by simp [writeAt]] at k
    exact fresh ((k e).symm ▸ m)
  · rintro ⟨h,t⟩ j r k s e
    simp only [List.mem_append,List.mem_singleton] at r s
    rcases r with r|rfl <;> rcases s with s|rfl
    · rw [stay _ r,stay _ s] at e
      exact h _ r _ s e
    · rw [stay _ r] at e
      simp only [writeAt,ite_true] at e
      exact False.elim (t _ r (Embeddings.symm _ _ e))
    · rw [stay _ s] at e
      simp only [writeAt,ite_true] at e
      exact False.elim (t _ s e)
    · rfl
theorem appendStep (hp : prime p) {u : Grid} {x : MapV (Fin p)}
    (m : matchesAt z u x) (r : represents z w a) (l : List Nat) (i : Nat)
    (fresh : i ∉ l) (s : System) :
    (separated l x ∧ accepts z (prepend w l u s)) ↔
      separated (l++[i]) (writeAt x i a) ∧ accepts z s := by
  rw [prefixRows,apart _ _ fresh]
  have samePair (j : Nat) := pairs hp r (m j)
  simp only [samePair]
  have := r.1
  grind
end Bans
end
section
-- Residual
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys Triples Bans
namespace Residual
def square (v : P) := prod v v
def equation (u : Grid) (e : Clause) :=
  let a := u e.2.1
  let b := u e.2.2
  diff (square (det a b)) (if e.1=1 then square (prod (D a) (D b)) else [])
def finish (g : Tests) (u : Grid) : Bans.System :=
  ((g.reverse.map (equation u)).filter (fun q => !q.isEmpty),[])
def suited (d : Spec) :=
  d.2.1.all (fun e => decide (e.1≤1)) &&
  (List.range d.1).all (fun i => (List.range d.1).any fun j => link d.2.1 1 i j)
theorem incident : sheet.all suited=true := by decide +kernel
variable {p : Nat} [NeZero p]
theorem squares (hp : prime p) (x y : Fin p) (h : y≠0) :
    (x*y)*(x*y)-y*y=0 ↔ sign x := by
  have t := Residues.cancel hp _ h
  have s := nozero hp (x-1) (x+1)
  unfold sign
  grind
theorem vanishes (hp : prime p) (e : Clause) (k : e.1≤1)
    {x : MapV (Fin p)} {u : Grid} {z : Fin p} (r : matchesAt z u x) :
    atX z (equation u e)=0 ↔
    if e.1=1 then sign (cross (x e.2.1) (x e.2.2))
    else if e.1=0 then cross (x e.2.1) (x e.2.2)=0 else same (x e.2.1) (x e.2.2) := by
  have a := r e.2.1
  have b := r e.2.2
  have nz : atX z (D (u e.2.1))*atX z (D (u e.2.2))≠0 := by
    simp [nozero hp,a.1,b.1]
  by_cases h : e.1=1
  · simp only [equation,h,ite_true,square,Polys.sub,Polys.mul,area a b]
    exact squares hp _ _ nz
  · have t : e.1=0 := by omega
    simp only [equation,t,Nat.zero_ne_one,ite_false,ite_true,square,Polys.sub,Polys.mul,atX]
    have f := nonzero hp a b
    have := nozero hp (atX z (det (u e.2.1) (u e.2.2))) (atX z (det (u e.2.1) (u e.2.2)))
    grind
theorem allEdges (hp : prime p) {d : Spec} (h : suited d)
    {x : MapV (Fin p)} {u : Grid} {z : Fin p} (r : matchesAt z u x) :
    accepts z (finish d.2.1 u) ↔ matchTests d.2.1 x := by
  simp only [suited,Bool.and_eq_true] at h
  have kind (e : Clause) (m : e ∈ d.2.1) : e.1≤1 :=
    _root_.of_decide_eq_true (List.all_eq_true.mp h.1 e m)
  constructor
  · intro t e m
    apply (vanishes hp e (kind e m) r).mp
    by_cases v : (equation u e).isEmpty
    · rw [List.isEmpty_iff.mp v,atX]
    exact t.1 _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,List.mem_reverse.mpr m,rfl⟩,by simp [v]⟩)
  · intro t
    refine ⟨?_,by simp [finish,avoids]⟩
    intro q b
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp b).1
    rw [List.mem_reverse] at m
    exact (vanishes hp e (kind e m) r).mpr (t e m)
private theorem notUnit (hp : prime p) (y z : Fin p)
    (e : 0*y-0*z=1 ∨ 0*y-0*z= -1) : False := by
  apply Residues.nontrivial hp
  rcases e with e|e <;> grind
theorem alive (hp : prime p) {d : Spec} (h : suited d) (x : MapV (Fin p))
    (r : matchTests d.2.1 x) : live d.1 x := by
  simp only [suited,Bool.and_eq_true] at h
  intro i m e
  obtain ⟨j,_,t⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h.2 i (List.mem_range.mpr m))
  have u : sign (cross (x i) (x j)) :=
    Recipe.transport d.2.1 1 i j t (by decide) x r _ _ (.inl rfl) (.inl rfl)
  rw [e,cross,sign] at u
  exact notUnit hp _ _ u
theorem terminal (hp : prime p) {d : Spec} (h : suited d) (l : List Nat)
    (within : ∀ i ∈ l, i<d.1) (cover : ∀ i<d.1, i ∈ l)
    {x : MapV (Fin p)} {u : Grid} {z : Fin p} (r : matchesAt z u x)
    (a : Pin.starts (Pin.initial (Fin p)) d.2.2.1 d.2.2.2.1 x) :
    Schedules.check d x=ind (separated l x ∧ accepts z (finish d.2.1 u)) := by
  rw [allEdges hp h r]
  have e : separated l x ↔ uniqueImages d.1 x :=
    ⟨fun t i m j n => t i (cover i m) j (cover j n),
     fun t i m j n => t i (within i m) j (within j n)⟩
  rw [e]
  have t := alive hp h x
  unfold Schedules.check Pin.meets DistinctIndex.valid ind hit
  split <;> split <;> grind
end Residual
end
section
-- Clear
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys Triples Bans Residual
namespace Clear
def failed : Bans.System := ([],[[]])
def next (u : Grid) (k a b h : Nat) :=
  if k=2 then singleStep (u a) (u b) else pairStep (u a) (u b) k h
def expand (g : Tests) (l : List Nat) : List Op → Grid → List Nat → Bans.System
  | [],u,[] => finish g u
  | (i,k,a,b)::q,u,h::t =>
    let w := next u k a b h
    prepend w l u (expand g (l++[i]) q (write u i w) t)
  | _,_,_ => failed
def system (d : Spec) (bits : List Nat) :=
  expand d.2.1 [d.2.2.1,d.2.2.2.1] (guide d) (Triples.initial d.2.2.1) bits
variable {p : Nat} [NeZero p]
theorem stalled (z : Fin p) (l : List Nat) (x : MapV (Fin p)) :
    ind (separated l x ∧ accepts z failed)=0 := by
  simp [ind,accepts,failed,avoids]
theorem lost {z : Fin p} (l : List Nat) (x : MapV (Fin p))
    (u : Grid) (w : T) (s : Bans.System) (e : atX z (D w)=0) :
    ind (separated l x ∧ accepts z (prepend w l u s))=0 := by
  simp [ind,prefixRows,e]
theorem more (d : Spec) (l : List Nat) (i : Nat)
    (fresh : i ∉ l) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l)
    (x : MapV (Fin p)) (c : Pin.starts (Pin.initial (Fin p)) d.2.2.1 d.2.2.2.1 x)
    (v : V (Fin p)) :
    Pin.starts (Pin.initial (Fin p)) d.2.2.1 d.2.2.2.1 (writeAt x i v) := by
  unfold Pin.starts
  rw [Signs.old _ _ fresh _ _ _ ma,Signs.old _ _ fresh _ _ _ mb]
  exact c
set_option maxHeartbeats 2000000
theorem translate (hp : prime p) (d : Spec) (e : suited d) (z : Fin p)
    (tail l : List Nat) (ok : checked d.1 d.2.1 l tail)
    (within : ∀ j ∈ l, j<d.1) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l)
    (u : Grid) (x : MapV (Fin p)) (m : matchesAt z u x)
    (c : Pin.starts (Pin.initial (Fin p)) d.2.2.1 d.2.2.2.1 x) (bits : List Nat) :
    Strings.run (inv hp) (Schedules.check d) z (plan d.2.1 l tail) x bits =
      ind (separated l x ∧ accepts z (expand d.2.1 l (plan d.2.1 l tail) u bits)) := by
  induction tail generalizing l u x bits with
  | nil =>
    cases bits with
    | nil =>
      have all (i : Nat) (h : i<d.1) : i ∈ l := by
        rw [checked] at ok
        exact _root_.of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr h))
      exact terminal hp e l within all m c
    | cons h t => exact (stalled z l x).symm
  | cons i tail ih =>
    cases bits with
    | nil =>
      obtain ⟨k,a,b,r⟩ : ∃ k a b, nextRule d.2.1 l i=(k,a,b) := ⟨_,_,_,rfl⟩
      rw [plan,r]
      exact (stalled z l x).symm
    | cons h t =>
      simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨sz,fresh⟩,_⟩,valid⟩ := ok
      have bd : ∀ j ∈ l++[i], j<d.1 := by
        intro j q
        simp only [List.mem_append,List.mem_singleton] at q
        rcases q with q|rfl
        · exact within _ q
        · exact sz
      have advance (v : V (Fin p)) (w : T) (s : represents z w v) :
          Strings.run (inv hp) (Schedules.check d) z (plan d.2.1 (l++[i]) tail) (writeAt x i v) t =
          ind (separated l x ∧ accepts z (prepend w l u
             (expand d.2.1 (l++[i]) (plan d.2.1 (l++[i]) tail) (write u i w) t))) := by
        rw [appendStep hp m s l i fresh]
        exact ih _ valid bd (List.mem_append_left _ ma) (List.mem_append_left _ mb)
          _ _ (overwrite m i s) (more d _ _ fresh ma mb x c v) t
      obtain ⟨k,a,b,r⟩ : ∃ k a b, nextRule d.2.1 l i=(k,a,b) := ⟨_,_,_,rfl⟩
      rw [plan,r,Strings.run,expand]
      by_cases f : k=2
      · simp only [next,f,ite_true]
        exact advance _ _ (freeStep hp (m a) (m b))
      simp only [next,ite_eq_right f]
      by_cases g : cross (x a) (x b)=0
      · rw [ite_eq_left g]
        exact (lost l x _ _ _ ((nonzero hp (m a) (m b)).mpr g)).symm
      rw [ite_eq_right g,←choice k h z]
      exact advance _ _ (twoStep hp (m a) (m b) k h g)
theorem distinctBase (hp : prime p) (a b : Nat) (e : a≠b) :
    separated [a,b] (beginAt (Fin p) a) := by
  have t : ¬same ((1:Fin p),0) (0,1) := by
    rintro (h|h) <;> apply Residues.nontrivial hp <;>
      simp only [Cuts.flip,Prod.mk.injEq] at h <;> grind
  have y : ¬same ((0:Fin p),1) (1,0) := fun r => t (Embeddings.symm _ _ r)
  simp [separated,beginAt,Pin.initial,bot,top,Ne.symm e,t,y]
theorem pointwise (hp : prime p) (d : Spec) (hd : d ∈ sheet)
    (bits : List Nat) (z : Fin p) :
    Strings.run (inv hp) (Schedules.check d) z (guide d) (beginAt (Fin p) d.2.2.1) bits =
    ind (accepts z (system d bits)) := by
  have ok := List.all_eq_true.mp Schedules.verified d hd
  have good := List.all_eq_true.mp incident d hd
  have t := translate hp d good z d.2.2.2.2 [d.2.2.1,d.2.2.2.1]
  obtain ⟨n,g,a,b,tail⟩ := d
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,ha,hb,_,ne⟩,c⟩,_⟩ := ok
  have bd : ∀ j ∈ [a,b], j<n := by simp [ha,hb]
  have st : Pin.starts (Pin.initial (Fin p)) a b (beginAt (Fin p) a) := by
    simp [Pin.starts,beginAt,Ne.symm ne,same]
  have r := t c bd (by simp) (by simp) _ _ (origin a z hp) st bits
  rw [and_iff_right (distinctBase hp a b ne)] at r
  exact r
noncomputable def roots (p : Nat) [NeZero p] (d : Spec) (s : Bans.System) :=
  total (inputs (List.finRange p) (guide d)) (fun z => ind (accepts z s))
theorem weight_eq (hp : prime p) (d : Spec) (hd : d ∈ sheet) (bits : List Nat) :
    weight hp d bits = roots p d (system d bits) :=
  eq_total _ _ _ (fun z _ => pointwise hp d hd bits z)
end Clear
end
section
-- Atlas
open Schedules Thirty
namespace Atlas
abbrev Entry := List Nat × Bans.System
def derive (d : Spec) (l : List (List Nat)) : List Entry :=
  l.map (fun bits => (bits, Clear.system d bits))
def observed := (sheet.zip rows).map (fun q => derive q.1 q.2)
def group (i : Nat) := observed[i]?.getD []
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
def rowA : List Entry := [
  ([0,1],([[3]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[2],[]],[[],[-2]]])),
  ([1,0],([[3]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[2],[]],[[],[2]]]))]
theorem exactA : group 0=rowA := by decide +kernel
def rowB : List Entry := [
  ([0,0,0,0],([[1,2,0,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[1,1]],[[],[-1,1]],[[-1,1]],[[1,1],[1,1]],[[3,-1],[1,1]],[[2],[0,2]],[[2],[2]],[[1,1],[0,2]],[[3,-1],[2]],[[1,1],[1,0,1]],[[3,-1],[1,2,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,1]],[[1,-1],[0,-1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[-1,3],[0,1,1]],[[-1,-1],[0,-1,-1]]])),
  ([1,0,0,0],([[1,-2,0,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[-1,1]],[[],[1,1]],[[1,1]],[[3,1],[-1,1]],[[1,-1],[-1,1]],[[2],[0,2]],[[2],[-2]],[[3,1],[-2]],[[1,-1],[0,2]],[[3,1],[-1,2,1]],[[1,-1],[-1,0,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,-1]],[[1,-1],[0,1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[1,3],[0,-1,1]],[[1,-1],[0,1,-1]]]))]
theorem exactB : group 1=rowB := by decide +kernel
def rowC : List Entry := [
  ([0,0,1,0],([[5]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[2]],[[-3],[-2]],[[3],[4]],[[-1],[-4]],[[-5],[-6]],[[3],[6]]])),
  ([1,1,0,0],([[5]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[-2]],[[-3],[2]],[[-1],[4]],[[3],[-4]],[[-5],[6]],[[3],[-6]]]))]
theorem exactC : group 2=rowC := by decide +kernel
def rowD : List Entry := [
  ([0,0,0,0],([[4,0,-1,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]]])),
  ([1,0,0,1],([[4,0,-1,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]]]))]
theorem exactD : group 3=rowD := by decide +kernel
def rowE : List Entry := [
  ([0,0,0,0],([[15]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]]])),
  ([1,0,1,1],([[15]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]]]))]
theorem exactE : group 4=rowE := by decide +kernel
def rowF : List Entry := [
  ([0,0,0,0,0],([[-1,0,11,-24,21,-8,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[0,3,-1],[3,-1]],[[2,1,-1],[3,-1]],[[1,2,-1],[2]],[[1,2,-1],[4,-2]],[[0,3,-1],[2]],[[2,1,-1],[4,-2]],[[1,1],[2]],[[1,3,-2],[4,-2]],[[0,1,-2,1],[1,-2,1]],[[2,1,-4,1],[5,-6,1]],[[-2,-3,0,1],[-6,2]],[[0,-3,-2,1],[0,-6,2]]])),
  ([0,0,0,0,1],([[3,-12,19,-16,9,-4,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[-2,1,-1],[-1,-1]],[[0,-1,-1],[-1,-1]],[[-1,0,-1],[-2]],[[-1,0,-1],[0,-2]],[[-2,1,-1],[-2]],[[0,-1,-1],[0,-2]],[[-1,-1],[-2]],[[-1,1,-2],[0,-2]],[[-2,1,0,1],[-3,2,1]],[[0,1,-2,1],[1,-2,1]],[[0,1,2,1],[-2,6]],[[2,1,0,1],[4,-2,2]]])),
  ([1,0,1,1,0],([[3,12,19,16,9,4,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[0,-1,1],[-1,1]],[[2,1,1],[-1,1]],[[1,0,1],[-2]],[[1,0,1],[0,2]],[[0,-1,1],[0,2]],[[2,1,1],[-2]],[[1,-1],[-2]],[[1,1,2],[0,2]],[[0,1,2,1],[1,2,1]],[[2,1,0,1],[-3,-2,1]],[[0,1,-2,1],[-2,-6]],[[-2,1,0,1],[4,2,2]]])),
  ([1,0,1,1,1],([[-1,0,11,24,21,8,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[-2,1,1],[3,1]],[[0,3,1],[3,1]],[[-1,2,1],[2]],[[-1,2,1],[4,2]],[[-2,1,1],[4,2]],[[0,3,1],[2]],[[-1,1],[2]],[[-1,3,2],[4,2]],[[-2,1,4,1],[5,6,1]],[[0,1,2,1],[1,2,1]],[[2,-3,0,1],[-6,-2]],[[0,-3,2,1],[0,6,2]]]))]
theorem exactF : group 5=rowF := by decide +kernel
def rowG : List Entry := [
  ([0,0,0,0,1],([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[2,-4],[4,-8]],[[0,2,-4],[2,-4]]])),
  ([0,0,0,1,0],([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[2,-4],[4,-8]],[[0,-2,4],[-2,4]]])),
  ([1,1,0,0,1],([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[2,4],[-4,-8]],[[0,-2,-4],[-2,-4]]])),
  ([1,1,0,1,0],([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[2,4],[-4,-8]],[[0,2,4],[2,4]]]))]
theorem exactG : group 6=rowG := by decide +kernel
def rowH : List Entry := [
  ([0,0,1,0,1],([[-9]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1]],[[-2],[-3]],[[],[-3]],[[-1],[-4]],[[-1],[-2]],[[-2],[-4]],[[],[-2]],[[],[1]],[[2],[5]],[[-3]],[[-5],[-3]],[[1],[-3]],[[-2],[-6]],[[-2],[]],[[-5],[-6]],[[1],[]],[[-1],[-3]],[[5],[9]],[[5],[12]],[[-1],[-6]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[1],[]],[[3],[6]],[[4],[6]],[[8],[12]]])),
  ([1,1,1,0,0],([[-9]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[2],[-3]],[[],[-3]],[[1],[-2]],[[1],[-4]],[[2],[-4]],[[],[-2]],[[-2],[5]],[[],[1]],[[-3]],[[-1],[-3]],[[5],[-3]],[[2],[-6]],[[2],[]],[[-1],[]],[[5],[-6]],[[1],[-3]],[[-5],[9]],[[-1],[6]],[[5],[-12]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[-1],[]],[[-3],[6]],[[8],[-12]],[[4],[-6]]]))]
theorem exactH : group 7=rowH := by decide +kernel
def rowI : List Entry := [
  ([0,0,0,1,0],([[0,0,0,8,-8,4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[2,-1]],[[2,-1,1],[-2,1]],[[-2,1,1],[-2,1]],[[0,0,1],[]],[[0,0,1],[-4,2]],[[0,2],[]],[[0,-2,2],[-4,2]],[[0,2,-1,-1],[4,0,-1]],[[0,-2,1,-1],[-4,4,-1]],[[0,2,-3,2],[4,-6,2]],[[0,-2,3],[-4,2]],[[0,-1,1]],[[],[2]],[[0,2,-2],[2]],[[0,1,-1],[2,-1,1]],[[0,1,-1],[2,1,-1]],[[0,1,-2,1],[2,-1,1]],[[0,1,0,-1],[2,1,-1]],[[0,0,-2,2],[0,-4,2]],[[],[0,0,-2]],[[0,0,0,1,-1],[0,0,3,-1]],[[0,0,2,-3,1],[0,4,-3,1]],[[0,2,-3,0,1],[4,0,-3,1]],[[0,2,-3,2,-1],[4,-4,3,-1]]])),
  ([0,0,1,0,0],([[0,0,0,-8,-8,-4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[-2,-1]],[[-2,-1,-1],[-2,-1]],[[2,1,-1],[-2,-1]],[[0,0,-1],[-4,-2]],[[0,0,-1],[]],[[0,-2,-2],[-4,-2]],[[0,2],[]],[[0,-2,-1,1],[-4,0,1]],[[0,2,1,1],[4,4,1]],[[0,2,3],[4,2]],[[0,-2,-3,-2],[-4,-6,-2]],[[0,1,1]],[[],[-2]],[[0,-2,-2],[-2]],[[0,-1,-1],[-2,1,1]],[[0,-1,-1],[-2,-1,-1]],[[0,-1,0,1],[-2,1,1]],[[0,-1,-2,-1],[-2,-1,-1]],[[0,0,2,2],[0,4,2]],[[],[0,0,-2]],[[0,0,-2,-3,-1],[0,-4,-3,-1]],[[0,0,0,1,1],[0,0,3,1]],[[0,2,3,0,-1],[4,0,-3,-1]],[[0,2,3,2,1],[4,4,3,1]]]))]
theorem exactI : group 8=rowI := by decide +kernel
def rowJ : List Entry := [
  ([0,0,0,0,0],([[4,0,-1,2,-1],[4,-4,4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2]],[[0,0,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,1],[2,-1,1]],[[0,0,-3,1],[2,-5,1]]])),
  ([0,0,0,0,1],([[4,0,-1,2,-1],[4,4,-4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2]],[[0,-2,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,1,1],[-2,3,1]],[[0,-2,-1,1],[-2,-1,1]]])),
  ([1,0,0,1,0],([[4,0,-1,-2,-1],[4,-4,-4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2,-2]],[[0,0,-1],[2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,-1],[2,-1,-1]],[[0,0,1,-1],[2,3,-1]]])),
  ([1,0,0,1,1],([[4,0,-1,-2,-1],[4,4,4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2,-2]],[[0,-2,-1],[-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,-3,-1],[-2,-5,-1]],[[0,-2,-1,-1],[-2,-1,-1]]]))]
theorem exactJ : group 9=rowJ := by decide +kernel
def rowK : List Entry := [
  ([0,0,1,0,0],([[7]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[-3]],[[-4],[-3]],[[2],[-3]],[[-1],[-6]],[[-1],[]],[[-4],[-6]],[[2],[]],[[-2],[-3]],[[4],[9]],[[5],[6]],[[-7],[-12]],[[1]],[[4],[5]],[[2],[5]],[[3],[6]],[[3],[4]],[[4],[6]],[[2],[4]],[[-2],[-3]],[[-4],[-7]],[[1],[2]],[[5],[8]],[[-10],[-18]],[[-8],[-12]]])),
  ([1,1,0,0,1],([[7]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[3]],[[2],[3]],[[-4],[3]],[[-1],[6]],[[-1],[]],[[2],[]],[[-4],[6]],[[-2],[3]],[[4],[-9]],[[-7],[12]],[[5],[-6]],[[1]],[[-2],[5]],[[-4],[5]],[[-3],[6]],[[-3],[4]],[[-2],[4]],[[-4],[6]],[[2],[-3]],[[4],[-7]],[[-5],[8]],[[-1],[2]],[[-10],[18]],[[-8],[12]]]))]
theorem exactK : group 10=rowK := by decide +kernel
def rowL : List Entry := [
  ([0,0,0,0,1],([[24]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[],[-2]],[[-4],[-4]],[[3],[5]],[[1],[1]],[[5],[5]],[[-1],[1]]])),
  ([1,0,1,1,0],([[24]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[4],[-4]],[[],[-2]],[[1],[-1]],[[3],[-5]],[[-5],[5]],[[1],[1]]]))]
theorem exactL : group 11=rowL := by decide +kernel
def book : List (List Entry) := [rowA,rowB,rowC,rowD,rowE,rowF,rowG,rowH,rowI,rowJ,rowK,rowL]
theorem collected : observed=book := by
  change [group 0,group 1,group 2,group 3,group 4,group 5,group 6,group 7,group 8,group 9,group 10,group 11]=book
  rw [exactA,exactB,exactC,exactD,exactE,exactF,exactG,exactH,exactI,exactJ,exactK,exactL,book]
end Atlas
end
section
-- Screens
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys Triples Bans Residual Clear Atlas Thirty
namespace Screens
def nonzeroPoly (f : P) := f.any (fun c => c != 0)
def possible (s : Bans.System) := s.2.all (fun row => row.any nonzeroPoly)
def survivors (d : Spec) :=
  (codes (guide d)).filter fun bits => possible (Clear.system d bits)
theorem zero {R : Type} [CommRing R] (x : R) (f : P) (h : ¬ nonzeroPoly f) :
    atX x f=0 := by
  induction f with
  | nil => rfl
  | cons a u ih =>
    simp [nonzeroPoly] at h
    rw [atX,h.1,Ring.intCast_zero,ih (by simpa [nonzeroPoly] using h.2)]
    grind
theorem necessary {p : Nat} [NeZero p] (z : Fin p) (s : Bans.System) (h : accepts z s) :
    possible s=true := by
  apply List.all_eq_true.mpr
  intro row m
  obtain ⟨f,r,nz⟩ := h.2 row m
  exact List.any_eq_true.mpr ⟨f,r,Classical.byContradiction fun u => nz (zero z f u)⟩
theorem rejected {p : Nat} [NeZero p] (hp : prime p) (d : Spec) (hd : d ∈ sheet)
    (bits : List Nat) (m : bits ∈ codes (guide d)) (h : bits ∉ survivors d) (z : Fin p) :
    Strings.run (inv hp) (Schedules.check d) z (guide d) (beginAt (Fin p) d.2.2.1) bits=0 := by
  rw [pointwise hp d hd]
  have n : ¬accepts z (Clear.system d bits) :=
    fun t => h (List.mem_filter.mpr ⟨m,necessary z _ t⟩)
  simp [ind,n]
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768
theorem identityTest : sheet.map survivors=rows := by decide +kernel
theorem totals :
    book.length=12 ∧ book.flatten.length=30 ∧
    (book.flatten.map fun r => r.2.1.length).sum=34 ∧
    (book.flatten.map fun r => r.2.2.length).sum=1180 ∧
    book.flatten.all (fun r => r.2.1.all nonzeroPoly)=true := by decide +kernel
end Screens
end
section
-- Bridge
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Residues Polys Triples Bans Residual Clear Atlas Thirty Screens
namespace Bridge
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
theorem align :
    sheet.zip book = (sheet.zip rows).map (fun r => (r.1,derive r.1 r.2)) := by
  have h : (sheet.zip rows).map Prod.fst=sheet := List.map_fst_zip (by decide +kernel)
  have q := List.zip_map' (l:=sheet.zip rows) (f:=Prod.fst) (g:=fun r => derive r.1 r.2)
  rw [h] at q
  rw [←collected]
  exact q
theorem identify (d : Spec) (entries : List Entry) (m : (d,entries) ∈ sheet.zip book) :
    ∃ bits, (d,bits) ∈ sheet.zip rows ∧ entries=derive d bits := by
  rw [align] at m
  obtain ⟨⟨u,b⟩,h,e⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨b,h,rfl⟩
theorem order (d : Spec) (l : List Entry) (m : (d,l) ∈ sheet.zip book) :
    l.map Prod.fst = survivors d := by
  obtain ⟨b,h,rfl⟩ := identify d l m
  have t (s : List Spec) (x : (List (List Nat))) (r : (d,x) ∈ s.zip (s.map survivors)) :
      x=survivors d := by
    induction s with
    | nil => simp at r
    | cons a s ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at r
      rcases r with ⟨u,v⟩|v
      · rw [u,v]
      · exact ih v
  rw [←identityTest] at h
  simp [derive,List.map_map,Function.comp_def,t _ _ h]
variable {p : Nat} [NeZero p]
theorem atParameter (hp : prime p) (d : Spec) (l : List Entry)
    (m : (d,l) ∈ sheet.zip book) (r : Entry) (q : r ∈ l) (z : Fin p) :
    Strings.run (inv hp) (Schedules.check d) z (guide d) (beginAt (Fin p) d.2.2.1) r.1 =
      ind (accepts z r.2) := by
  obtain ⟨b,h,rfl⟩ := identify d l m
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp q
  exact pointwise hp d (Thirty.member h).1 bits z
theorem count (hp : prime p) (odd : p%2=1) (d : Spec) (l : List Entry)
    (m : (d,l) ∈ sheet.zip book) :
    Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total l (fun r => roots p d r.2) := by
  obtain ⟨b,h,rfl⟩ := identify d l m
  rw [(Thirty.paper_rows hp odd).2.2.2.2 d b h]
  have e := eq_total b (weight hp d) (fun bits => roots p d (Clear.system d bits))
    (fun bits _ => weight_eq hp d (Thirty.member h).1 bits)
  rw [e]
  simp only [derive,total,List.map_map,Function.comp_def]
theorem certificate (hp : prime p) (odd : p%2=1) :
    sheet.length=12 ∧ book.length=12 ∧ book.flatten.length=30 ∧
    (book.flatten.map fun r => r.2.1.length).sum=34 ∧
    (book.flatten.map fun r => r.2.2.length).sum=1180 ∧
    book.flatten.all (fun r => r.2.1.all nonzeroPoly)=true ∧
    (sheet.map (fun d => (codes (guide d)).length)).sum=200 ∧
    ∀ d l, (d,l) ∈ sheet.zip book →
      l.map Prod.fst=survivors d ∧
      (∀ r ∈ l, ∀ z : Fin p,
        Strings.run (inv hp) (Schedules.check d) z (guide d) (beginAt (Fin p) d.2.2.1) r.1 =
          ind (accepts z r.2)) ∧
      (∀ b ∈ codes (guide d), b ∉ l.map Prod.fst → ∀ z : Fin p,
        Strings.run (inv hp) (Schedules.check d) z (guide d) (beginAt (Fin p) d.2.2.1) b=0) ∧
      Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 = total l (fun r => roots p d r.2) := by
  obtain ⟨a,b,c,e,f⟩ := totals
  refine ⟨rfl,a,b,c,e,f,Schedules.counts.2.1,?_⟩
  intro d l m
  refine ⟨order d l m,atParameter hp d l m,?_,count hp odd d l m⟩
  obtain ⟨bits,h,_⟩ := identify d l m
  rw [order d l m]
  exact fun b => rejected hp d (Thirty.member h).1 b
end Bridge
end
