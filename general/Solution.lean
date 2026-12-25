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
-- Avoidance
open Sieve
namespace Avoidance
variable {X I : Type}
theorem paired (S E Y : I → Bool) (prev next : I → I)
    (left : ∀ i, prev (next i) = i)
    (forces : ∀ i, Y i → E i ∧ E (prev i)) :
    (∃ i, S i ∧ E i) ↔
      (∃ i, S i ∧ E i ∧ Y i = false ∧ Y (next i) = false) ∨
      (∃ i, Y i ∧ (S i ∨ S (prev i))) := by
  constructor
  · rintro ⟨i,si,ei⟩
    cases a : Y i with
    | true => exact .inr ⟨i,a,.inl si⟩
    | false =>
      cases b : Y (next i) with
      | true => exact .inr ⟨_,b,.inr (by rwa [left])⟩
      | false => exact .inl ⟨i,si,ei,a,b⟩
  · rintro (⟨i,si,ei,_⟩|⟨i,yi,si|si⟩)
    · exact ⟨i,si,ei⟩
    · exact ⟨i,si,(forces i yi).1⟩
    · exact ⟨_,si,(forces i yi).2⟩
theorem permSum (a b : List Int) (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g
theorem intensity (l : List I) (prev : I → I) (s : I → Bool)
    (cycle : (l.map prev).Perm l) :
    total l (fun i => hit (s i) + hit (s i || s (prev i))) =
      2 * total l (fun i => hit (s i)) + total l (fun i => hit (s i && !s (prev i))) := by
  have aux (r : List I) :
      total r (fun i => hit (s i) + hit (s i || s (prev i))) =
      total r (fun i => hit (s i)) + total (r.map prev) (fun i => hit (s i)) +
        total r (fun i => hit (s i && !s (prev i))) := by
    induction r with
    | nil => simp [total]
    | cons x r ih =>
      have he : hit (s x || s (prev x)) = hit (s (prev x)) + hit (s x && !s (prev x)) := by
        cases s x <;> cases s (prev x) <;> decide
      simp only [total,List.map_cons,List.sum_cons] at *
      omega
  have h : total (l.map prev) (fun i => hit (s i)) = total l (fun i => hit (s i)) :=
    permSum _ _ (cycle.map (fun i => hit (s i)))
  rw [aux,h]; omega
abbrev Event (X : Type) := X → Bool
def mass (w : List X) (f : Event X) := total w (fun x => hit (f x))
def noneOf (l : List (Event X)) : Event X := fun x => !(l.any (fun f => f x))
def both (F G : Event X) : Event X := fun x => F x && G x
theorem mass_bounds (w : List X) (f : Event X) :
    0 ≤ mass w f ∧ mass w f ≤ w.length := by
  induction w with
  | nil => simp [mass,total]
  | cons x w ih =>
    have h : 0 ≤ hit (f x) ∧ hit (f x) ≤ 1 := by cases f x <;> decide
    simp only [mass,total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem step (w : List X) (F : Event X) (l : List (Event X)) :
    mass w (noneOf (F::l)) = mass w (noneOf l) - mass w (both F (noneOf l)) := by
  induction w with
  | nil => simp [mass,total]
  | cons x w ih =>
    have h : hit (noneOf (F::l) x) = hit (noneOf l x) - hit (both F (noneOf l) x) := by
      simp only [noneOf,List.any_cons,both]
      cases F x <;> cases l.any (fun f => f x) <;> decide
    simp only [mass,total,List.map_cons,List.sum_cons] at *
    omega
def gap (w : List X) (F H : Event X) :=
  (w.length : Int)*mass w (both F H) - mass w F * mass w H
def within (a e : Int) := -e ≤ a ∧ a ≤ e
theorem scaled {a e k : Int} (h : within a e) (hk : 0 ≤ k) :
    within (k*a) (k*e) := by
  have lo := Int.mul_le_mul_of_nonneg_left h.1 hk
  have hi := Int.mul_le_mul_of_nonneg_left h.2 hk
  unfold within
  rw [Int.mul_neg] at lo
  omega
theorem add {a b e f : Int} (h : within a e) (g : within b f) :
    within (a+b) (e+f) := by unfold within at *; omega
theorem omit_tests (w : List X) (F H H' M : Event X)
    (rel : ∀ x, H x = (H' x && !M x)) (err : Int)
    (far : within (gap w F H') err) :
    within (gap w F H) (err + (w.length : Int)*mass w (both F M) + mass w F * mass w M) := by
  have inc (G : Event X) : within (mass w (both G H) - mass w (both G H'))
        (mass w (both G M)) := by
    clear far
    induction w with
    | nil => simp [within,mass,total]
    | cons x l ih =>
      have pt : within (hit (both G H x) - hit (both G H' x)) (hit (both G M x)) := by
        simp only [within,both,rel]
        cases G x <;> cases H' x <;> cases M x <;> decide
      simp only [mass,total,List.map_cons,List.sum_cons,within] at *
      omega
  have a := scaled (inc F) (Int.natCast_nonneg w.length)
  have b : within (mass w H - mass w H') (mass w M) := by
    have he (A : Event X) : both (fun _ => true) A = A := by
      funext x; simp [both]
    simpa only [he] using inc (fun _ => true)
  have c := scaled b (mass_bounds w F).1
  rw [Int.mul_sub] at c
  rw [Int.mul_sub] at a
  unfold within at far a c ⊢
  unfold gap at far ⊢
  omega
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
theorem product_error (w : List X) (l : List (Event X))
    (cost : Event X → List (Event X) → Int)
    (h : valid w cost l) :
    within (delta w l) ((w.length : Int)^l.length * budget cost l) := by
  induction l with
  | nil =>
    have he : mass w (noneOf []) = w.length := by
      clear h
      induction w with
      | nil => simp [mass,total]
      | cons x l ih =>
        simp only [mass,total,List.map_cons,List.sum_cons,List.length_cons] at *
        have h1 : hit (noneOf ([] : List (Event X)) x) = 1 := by rfl
        omega
    simp [within,delta,prod,he,budget]
  | cons f l ih =>
    obtain ⟨hf,ht⟩ := (show _ ∧ _ from h)
    specialize ih ht
    let q : Int := w.length
    have b := mass_bounds w f
    have hk : 0 ≤ q - mass w f := by unfold q; omega
    have a := scaled ih hk
    have c := scaled hf (Int.pow_nonneg (m:=l.length+1) (Int.natCast_nonneg w.length))
    have eq : delta w (f::l) =
        (q-mass w f)*delta w l + q^(l.length+1)*gap w f (noneOf l) := by
      simp only [q,delta,prod,List.map_cons,List.prod_cons,List.length_cons,
        Int.pow_succ,step,gap]
      grind
    rw [eq]
    have t := add a c
    have ok := Int.le_trans ih.1 ih.2
    have nn : 0 ≤ (w.length : Int)^l.length * budget cost l := by omega
    have upper := Int.mul_le_mul_of_nonneg_right (show q-mass w f ≤ q by omega) nn
    simp only [List.length_cons,budget,Int.pow_succ,q] at t upper ⊢
    have adj : ((w.length : Int)^l.length * w.length)*(cost f l + budget cost l) =
        w.length*((w.length : Int)^l.length * budget cost l) +
        ((w.length : Int)^l.length * w.length)*cost f l := by grind
    rw [adj]
    unfold within at t ⊢
    omega
theorem peak (u v : Int) (hu : 0 ≤ u) (hv : 0 < v) :
    27*(u^2*v-u^3) ≤ 4*v^3 ∧ (27*(u^2*v-u^3) = 4*v^3 ↔ 3*u = 2*v) := by
  have he : 4*v^3-27*(u^2*v-u^3) = (3*u-2*v)^2*(3*u+v) := by grind
  have pos : 0 < 3*u+v := by omega
  have nonneg := Int.sq_nonneg (3*u-2*v)
  have pr := Int.mul_nonneg nonneg (Int.le_of_lt pos)
  have iff : (3*u-2*v)^2*(3*u+v) = 0 ↔ 3*u = 2*v := by
    rw [Int.mul_eq_zero, show (3*u-2*v)^2 = (3*u-2*v)*(3*u-2*v) by grind, Int.mul_eq_zero]
    omega
  omega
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
        406*p^3-7924*p^2+57414*p-151102-980*a-476*b-1806*c-1064*(d+e)+2058*δ)] := by
  rw [Exclusions.evaluate l nd full ok]
  exact Rows.collect _ _ _ _ _ _ _
end Frieze
end
