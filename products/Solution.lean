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
-- Completion
open Lean.Grind Cuts Strata
open scoped Classical
namespace Completion
variable {R : Type} [CommRing R]
def wrap (b : List R) : List R :=
  let t := M b
  (-(t.a*t.b)) :: (b++[t.a*t.c])
theorem ends (b : List R) (x y : R) (h : solution (x::(b++[y]))) :
    wrap b = x::(b++[y]) := by
  have k := (cap b).mp ⟨x,y,h⟩
  obtain ⟨s,_,e⟩ := h
  rw [M,concat,one] at e
  simp only [K,sign] at k
  simp only [wrap,mul,step,scalar,Mat.mk.injEq] at e ⊢
  have ex : -((M b).a*(M b).b) = x := by grind
  have ey : (M b).a*(M b).c = y := by grind
  rw [ex,ey]
theorem success (b : List R) : solution (wrap b) ↔ sign (K b) := by
  constructor
  · exact fun s => (cap b).mp ⟨_,_,s⟩
  · intro h
    obtain ⟨x,y,e⟩ := (cap b).mpr h
    rw [ends _ _ _ e]
    exact e
theorem inject (a b : List R) (e : wrap a = wrap b) : a=b := by
  have eq := congrArg (fun w : List R => w.tail.dropLast) e
  simpa [wrap] using eq
theorem length (b : List R) : (wrap b).length=b.length+2 := by
  simp [wrap]
variable {p : Nat} [NeZero p]
def accept (b : List (Fin p)) := decide (K b = 1 ∨ K b = -1)
def middles (p : Nat) [NeZero p] (k : Nat) := (words p k).filter accept
theorem bijection (p : Nat) [NeZero p] (k : Nat) :
    ((middles p k).map wrap).Perm (solutions p (k+2)) := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map _ _ ((words_nd p k).filter accept) (fun a _ b _ e => inject a b e))
    (sol_nd p (k+2))).mpr
  intro w
  rw [List.mem_map,sol_mem]
  constructor
  · rintro ⟨b,h,rfl⟩
    simp only [List.mem_filter,words_mem,accept,decide_eq_true_eq] at h
    exact ⟨by rw [length,h.1], (success b).mpr h.2⟩
  · rintro ⟨len,s⟩
    cases w with
    | nil => simp at len
    | cons a w =>
      obtain ⟨b,y,rfl⟩ : ∃ b y, w=b++[y] := by
        have t := List.reverse_reverse w
        generalize w.reverse = v at t
        cases v with
        | nil => simp at t;subst w;simp at len
        | cons y r => exact ⟨r.reverse,y,by simpa using t.symm⟩
      refine ⟨b,?_,ends _ _ _ s⟩
      simp only [List.mem_filter,words_mem,accept,decide_eq_true_eq]
      exact ⟨by simpa using len, (cap b).mp ⟨a,y,s⟩⟩
theorem interior (b : List R) (i j : Nat) (h : Frieze.diagonal (b.length+2) i j) :
    Arcs.middle (wrap b) (i,j) = (b.drop i).take (j-i-1) := by
  unfold Frieze.diagonal at h
  simp only [wrap,Arcs.middle,List.drop_succ_cons]
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]
end Completion
end
section
-- Five
open Cuts Strata Diagonals Sieve Arcs Labelled
open scoped Classical
namespace Five
variable {p : Nat} [NeZero p]
abbrev Bits := Bool × Bool × Bool × Bool × Bool
abbrev Chord := Nat × Nat
def pick (s : List Chord) : Bits :=
  (s.contains (1,4),s.contains (0,2),s.contains (1,3),s.contains (2,4),s.contains (0,3))
def fits (q : Bits) (a b c d e : Fin p) : Bool :=
  (!q.1 || decide (a=1 ∨ a= -1)) &&
  (!q.2.1 || decide (b=1 ∨ b= -1)) &&
  (!q.2.2.1 || decide (c=1 ∨ c= -1)) &&
  (!q.2.2.2.1 || decide (d=1 ∨ d= -1)) &&
  (!q.2.2.2.2 || decide (e=1 ∨ e= -1))
def check (q : Bits) : List (Fin p) → Bool
  | [a,b,c,d,e] => fits q a b c d e
  | _ => false
noncomputable def count (p : Nat) [NeZero p] (q : Bits) : Int :=
  ((solutions p 5).filter (check q)).length
omit [NeZero p] in
theorem shape (w : List (Fin p)) (h : w.length=5) :
    ∃ a b c d e, w=[a,b,c,d,e] := by
  match w with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h
theorem pair (a b c d e : Fin p) (h : solution [a,b,c,d,e]) :
    sign (K [b,c]) ↔ sign e := by
  have g : solution [d,e,a,b,c] := Arcs.rotate [a,b,c] [d,e] h
  have k : K [e] = e := by rw [K,one];rfl
  rw [←k]
  exact ⟨complement [b,c] [e] d a g,complement [e] [b,c] a d h⟩
theorem flags (a b c d e : Fin p) (h : solution [a,b,c,d,e])
    (s : List Chord) (m : s ∈ subsets (testList 5)) :
    s.all (flag [a,b,c,d,e]) = fits (pick s) a b c d e := by
  have g : solution [b,c,d,e,a] := Arcs.rotate [a] [b,c,d,e] h
  have k (x : Fin p) : K [x]=x := by rw [K,one];rfl
  have t (l : List Chord) (f : Chord → Bool) (sub : l ⊆ testList 5) :
      l.all f = true ↔
        ((1,4) ∈ l → f (1,4)) ∧ ((0,2) ∈ l → f (0,2)) ∧
        ((1,3) ∈ l → f (1,3)) ∧ ((2,4) ∈ l → f (2,4)) ∧ ((0,3) ∈ l → f (0,3)) := by
    rw [List.all_eq_true]
    constructor
    · intro H; exact ⟨H _,H _,H _,H _,H _⟩
    · intro H x hx
      have z : x ∈ ([(0,2),(0,3),(1,3),(1,4),(2,4)] : List Chord) := sub hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl|rfl|rfl|rfl|rfl <;> exact (by solve | exact H.1 hx | exact H.2.1 hx | exact H.2.2.1 hx | exact H.2.2.2.1 hx | exact H.2.2.2.2 hx)
  apply Bool.eq_iff_iff.mpr
  rw [t _ _ ((subset_spec _ _).mp m).subset]
  simp only [flag,decide_eq_true_eq]
  change (((1,4) ∈ s → sign (K [c,d])) ∧ ((0,2) ∈ s → sign (K [b])) ∧
    ((1,3) ∈ s → sign (K [c])) ∧ ((2,4) ∈ s → sign (K [d])) ∧
    ((0,3) ∈ s → sign (K [b,c]))) ↔ _
  rw [pair _ _ _ _ _ h,pair _ _ _ _ _ g,k,k,k]
  simp [fits,pick,sign]
  grind
theorem convert (p : Nat) [NeZero p] (s : List Chord) (m : s ∈ subsets (testList 5)) :
    allow p 5 s = count p (pick s) := by
  rw [count,mass]
  apply eq_total
  intro w hw
  obtain ⟨n,h⟩ := (sol_mem _ _ _).mp hw
  obtain ⟨a,b,c,d,e,rfl⟩ := shape w n
  exact congrArg hit (flags a b c d e h s m)
def turn (q : Bits) : Bits := (q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2,q.1)
theorem cyclic (p : Nat) [NeZero p] (q : Bits) : count p (turn q) = count p q := by
  have f : ((solutions p 5).map Anchors.shift).Perm (solutions p 5) := by
    apply (List.perm_ext_iff_of_nodup (nodup_map _ _ (sol_nd p 5)
      (fun x _ y _ e => by simpa only [Anchors.back_shift] using congrArg Anchors.unshift e))
      (sol_nd p 5)).mpr
    intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨x,m,rfl⟩
      simpa only [sol_mem,Anchors.shift_len,Anchors.shift_ok] using m
    · intro h
      refine ⟨Anchors.unshift w,?_,Anchors.shift_back w⟩
      rw [←Anchors.shift_back w,sol_mem,Anchors.shift_len,Anchors.shift_ok] at h
      exact (sol_mem _ _ _).mpr h
  unfold count
  rw [←(f.filter (check (turn q))).length_eq,List.filter_map,List.length_map]
  congr 2
  apply List.filter_congr
  intro w hw
  obtain ⟨a,b,c,d,e,rfl⟩ := shape w ((sol_mem _ _ _).mp hw).1
  change fits (turn q) b c d e a = fits q a b c d e
  simp only [turn,fits]
  ac_rfl
def a1 : Bits := (true,false,false,false,false)
def a2 : Bits := (true,true,false,false,false)
def a3 : Bits := (true,false,true,false,false)
def a4 : Bits := (true,true,true,false,false)
def a5 : Bits := (true,true,false,true,false)
def a6 : Bits := (true,true,true,true,false)
def a7 : Bits := (true,true,true,true,true)
def orbit (q : Bits) (t : Int) :=
  [(q,t),(turn q,t),(turn (turn q),t),(turn (turn (turn q)),t),(turn (turn (turn (turn q))),t)]
def table := [(pick [],1)] ++ orbit a1 (-1) ++ orbit a2 1 ++ orbit a3 1 ++
  orbit a4 (-1) ++ orbit a5 (-1) ++ orbit a6 1 ++ [(a7,-1)]
def mark (s : List Chord) := (pick s,alt s)
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
theorem orbits :
    ((subsets (testList 5)).map mark).Perm table := by decide +kernel
def numerical (p : Nat) [NeZero p] (q : Bits) : Int :=
  ((words p 5).filter (fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a) && check q w)).length
theorem computable_count (p : Nat) [NeZero p] (q : Bits) : count p q = numerical p q := by
  unfold count numerical solutions
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  unfold solution
  obtain ⟨a,b,c,d⟩ := M w
  simp only [scalar,sign,Mat.mk.injEq]
  constructor
  · rintro ⟨r,s,hs,g⟩;grind
  · rintro ⟨⟨h,hb,hc,hd⟩,r⟩
    exact ⟨r,a,h,rfl,hb,hc,hd⟩
theorem binary :
    (solutions 2 5).length = 5 ∧
    count 2 (pick [])=5 ∧ count 2 a1=3 ∧ count 2 a2=2 ∧ count 2 a3=1 ∧
    count 2 a4=1 ∧ count 2 a5=0 ∧ count 2 a6=0 ∧ count 2 a7=0 := by
  constructor
  · have b := Binary.binary_count 5 (by decide)
    change 6*((solutions 2 5).length:Int) = 30 at b
    omega
  · simp only [computable_count]
    decide +kernel
theorem small :
    count 3 a1=14 ∧ count 3 a2=10 ∧ count 3 a3=8 ∧ count 3 a4=6 ∧
    count 3 a5=4 ∧ count 3 a6=2 ∧ count 3 a7=0 := by
  simp only [computable_count]
  decide +kernel
theorem group (F : Bits → Int → Int) (rot : ∀ q t, F (turn q) t = F q t) :
    total (subsets (testList 5)) (fun s => F (pick s) (alt s)) =
      F (pick []) 1 + 5*F a1 (-1) + 5*F a2 1 + 5*F a3 1 + 5*F a4 (-1) +
      5*F a5 (-1) + 5*F a6 1 + F a7 (-1) := by
  let f := fun z : Bits × Int => F z.1 z.2
  have eq := Mobius.sum_congr _ _ (orbits.map f)
  rw [List.map_map] at eq
  change total _ _ = total _ _ at eq
  refine eq.trans ?_
  simp only [total,table,List.map_append,List.sum_append,orbit,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,f,rot]
  omega
theorem rows (p : Nat) [NeZero p] (odd : p%2=1) :
    (((solutions p 5).filter rr).length : Int) =
      5*count p a1-5*count p a2-5*count p a3+5*count p a4+5*count p a5-5*count p a6+count p a7 ∧
    (((solutions (2*p) 5).filter (oc p)).length : Int) =
      10*count p a1-15*count p a2-20*count p a3+20*count p a4+25*count p a5-25*count p a6+5*count p a7 := by
  obtain ⟨b,h0,h1,h2,h3,h4,h5,h6,h7⟩ := binary
  constructor
  · let F := fun q (t : Int) => (if q=pick [] then 0 else -t)*count p q
    have rot : ∀ q t, F (turn q) t = F q t := by
      intro q t
      have key : turn q=pick [] ↔ q=pick [] := by simp [turn,pick];grind
      simp only [F,cyclic, key]
    rw [ordinary]
    refine Eq.trans (b := total (subsets (testList 5)) (fun s => F (pick s) (alt s))) ?_ ?_
    · apply eq_total
      intro s m
      have z : (subsets (testList 5)).all (fun s => decide ((pick s=pick []) ↔ s=[])) := by decide +kernel
      have u := of_decide_eq_true ((List.all_eq_true.mp z) s m)
      simp only [F,u,convert _ s m]
    · rw [group F rot]
      simp only [F,ite_true,show a1≠pick [] by decide,show a2≠pick [] by decide,
        show a3≠pick [] by decide,show a4≠pick [] by decide,show a5≠pick [] by decide,
        show a6≠pick [] by decide,show a7≠pick [] by decide,ite_false]
      grind
  · let F := fun q (t : Int) => -t*(5-count 2 q)*count p q
    have rot : ∀ q t, F (turn q) t = F q t := by simp [F,cyclic]
    rw [obstruction odd 5 (by decide)]
    refine Eq.trans (b := total (subsets (testList 5)) (fun s => F (pick s) (alt s))) ?_ ?_
    · apply eq_total
      intro s m
      simp only [F,b,convert _ s m];rfl
    · rw [group F rot]
      simp only [F,h0,h1,h2,h3,h4,h5,h6,h7]
      grind
end Five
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
-- Batches
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs
open scoped Classical
namespace Batches
abbrev Witness := Nat × List Nat × List Nat
abbrev Row := Graph × Int × Int × List Witness
def select (k : Nat) : Graph → Graph
  | [] => []
  | d::t => if k.testBit t.length then d::select k t else select k t
def cuts (n k : Nat) := select k (testList n)
theorem valid (k : Nat) (s : Graph) : (select k s).Sublist s := by
  induction s with
  | nil => exact .slnil
  | cons a s ih =>
    rw [select]
    split
    · exact ih.cons_cons _
    · exact ih.cons _
theorem admissible (n k : Nat) : Anchors.admissible n (cuts n k) :=
  Anchors.list_valid _ _ ((subset_spec _ _).mpr (valid k _))
def binary (n : Nat) :=
  (words 2 n).filter fun w =>
    let t := M w
    decide ((t.a=1 ∨ t.a= -1) ∧ t.b=0 ∧ t.c=0 ∧ t.d=t.a)
def compatible (B : List (List (Fin 2))) (s : Graph) : Int :=
  (B.filter fun w => s.all fun d =>
    let x := K (middle w d)
    decide (x=1 ∨ x= -1)).length
theorem binary_exact (n : Nat) : solutions 2 n=binary n := by
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold solution
  obtain ⟨a,b,c,d⟩ := M w
  simp only [scalar,sign,Mat.mk.injEq]
  constructor
  · rintro ⟨r,s,hs⟩;grind
  · rintro ⟨h,hb,hc,hd⟩
    exact ⟨a,h,rfl,hb,hc,hd⟩
theorem compatible_exact (n : Nat) (s : Graph) :
    allow 2 n s=compatible (binary n) s := by
  rw [allow,←mass,binary_exact]
  unfold compatible
  congr 2
  apply List.filter_congr
  intro w _
  have g : (fun d => let x := K (middle w d); decide (x=1 ∨ x= -1)) = flag w := by
    funext d
    apply Bool.eq_iff_iff.mpr
    unfold flag
    change decide (_ ∨ _) = true ↔ decide (sign _) = true
    rw [decide_eq_true_eq,decide_eq_true_eq];rfl
  rw [g]
def test (n : Nat) (t : Graph) (r : Int) (u : Witness) :=
  let s := cuts n u.1
  decide (s≠[] ∧ -alt s=r) && Relabel.check n s t u.2.1 u.2.2
def check (n : Nat) (B : List (List (Fin 2))) (row : Row) :=
  let (t,a,b,us) := row
  match us with
  | [] => false
  | u::_ =>
    let s := cuts n u.1
    let r := -alt s
    let c := compatible B s
    decide (a=(us.length:Int)*r ∧ b=a*((B.length:Int)-c)) &&
      us.all (test n t r)
def keys (row : Row) := row.2.2.2.map Prod.fst
def mask : List Nat → Nat
  | [] => 0
  | i::l => 2^i ||| mask l
theorem member (l : List Nat) (k : Nat) :
    (mask l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a:=a)]
theorem bijective (a b : List Nat) (nd : a.Nodup) (h : a ⊆ b) (e : a.length=b.length) :
    a.Perm b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons k a ih =>
    have i := h (by simp : k ∈ k::a)
    have t := List.nodup_cons.mp nd
    apply List.Perm.trans _ (List.perm_cons_erase i).symm
    apply List.Perm.cons
    apply ih _ t.2
    · intro x m
      have ne : x≠k := by intro eq;subst x;exact t.1 m
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem k m))
    · rw [List.length_erase_of_mem i,←e];simp
theorem coverage (l : List Nat) (n : Nat) (e : l.length=n) (m : mask l = 2^n-1) :
    (List.range n).Perm l := by
  apply bijective _ _ List.nodup_range _ (by simp [e])
  intro k h
  rw [←member,m,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact List.mem_range.mp h
end Batches
end
section
-- Weights
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs Batches GraphMass
open scoped Classical
namespace Weights
variable {p : Nat} [NeZero p]
theorem tested (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1)
    (n : Nat) (hn : 3≤n) (t : Graph) (r : Int) (u : Witness) (m : test n t r u) :
    let s := cuts n u.1
    s≠[] ∧ -alt s=r ∧
    realizes (Fin p) n t ((E.length:Int)*allow p n s) ∧
    H (Fin p) n t = (E.length:Int)*allow p n s ∧ H (Fin 2) n t=6*allow 2 n s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at m
  have z := Batches.admissible n u.1
  have a := Relabel.transport _ hn _ _ _ _ z m.2 _ (realize nz E f n hn _ z)
  have b := Relabel.transport _ hn _ _ _ _ z m.2 _ (realize (by decide) GraphMass.binary index_two n hn _ z)
  exact ⟨m.1.1,m.1.2,a,evaluate _ _ _ a,evaluate _ _ _ b⟩
noncomputable def term (p : Nat) [NeZero p] (n : Nat) (o : Bool) (s : Graph) : Int :=
  (if o then -alt s*((solutions 2 n).length-allow 2 n s)
      else if s=[] then 0 else -alt s)*allow p n s
def coeff (o : Bool) (row : Row) := if o then row.2.2.1 else row.2.1
theorem block (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1)
    (n : Nat) (hn : 3≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (row : Row) (m : check n B row) (o : Bool) :
    total (keys row) (fun k => (E.length:Int)*term p n o (cuts n k)) =
    coeff o row * H (Fin p) n row.1 := by
  rcases row with ⟨t,a,b,l⟩
  cases l with
  | nil => contradiction
  | cons u l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at m
    let s := cuts n u.1
    let r := -alt s
    let c := compatible B s
    let d := if o then r*((B.length:Int)-c) else r
    have h : H (Fin 2) n t=6*c := by
      have z := (tested E f nz n hn t _ u (m.2 _ (by simp))).2.2.2.2
      rw [compatible_exact,be] at z
      exact z
    have k : coeff o (t,a,b,u::l)=((u::l).length:Int)*d := by
      have j : a=((u::l).length:Int)*r := m.1.1
      have w : b=a*((B.length:Int)-c) := m.1.2
      cases o <;> simp only [coeff,d,Bool.false_eq_true,ite_false,ite_true] <;> grind
    have eq : total (keys (t,a,b,u::l)) (fun i => (E.length:Int)*term p n o (cuts n i)) =
        total (keys (t,a,b,u::l)) (fun _ => d*H (Fin p) n t) := by
      apply eq_total
      intro i hi
      obtain ⟨v,g,rfl⟩ := List.mem_map.mp hi
      obtain ⟨ne,ar,_,y,z⟩ := tested E f nz n hn t r v (m.2 v g)
      have aa : allow 2 n (cuts n v.1)=c := by omega
      rw [term,ite_eq_right ne,ar,aa,binary_exact,be,y]
      cases o <;> simp only [d,Bool.false_eq_true,ite_false,ite_true] <;> grind
    rw [eq,Farey.entries,keys,List.length_map,k]
    exact (Int.mul_assoc _ _ _).symm
theorem empty (p : Nat) [NeZero p] (n : Nat) (o : Bool) :
    term p n o []=0 := by
  have e : allow 2 n []=((solutions 2 n).length:Int) := by
    rw [allow,←mass,List.filter_eq_self.mpr (by simp)]
  simp [term,e]
noncomputable def tabulate (p : Nat) [NeZero p] (n : Nat) (o : Bool) (rows : List Row) :=
  total rows (fun r => coeff o r * H (Fin p) n r.1)
theorem collect (E : List (Mat (Fin p))) (f : frames E) (nz : (0:Fin p)≠1)
    (n : Nat) (hn : 3≤n) (o : Bool)
    (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (rows : List Row) (m : rows.all (check n B))
    (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n)))
    (v : cuts n 0=[]) :
    (E.length:Int)*total (subsets (testList n)) (term p n o)=tabulate p n o rows := by
  let F (s : Graph) := (E.length:Int)*term p n o s
  have eq := Mobius.sum_congr _ _ (u.map F)
  change total _ F=total _ F at eq
  rw [←scale]
  change total _ F = _
  rw [←eq]
  have z : F (cuts n 0)=0 := by simp [F,v,empty]
  simp only [total,List.map_cons,List.map_map,List.sum_cons,z,Int.zero_add]
  change total (rows.flatMap keys) (fun k => F (cuts n k))=_
  rw [Mobius.flat_total]
  exact eq_total _ _ _ fun r h => block E f nz n hn B be _ (List.all_eq_true.mp m r h) o
theorem original (hp : Residues.prime p) (odd : p%2=1)
    (n : Nat) (hn : 5≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (rows : List Row) (m : rows.all (check n B))
    (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n)))
    (v : cuts n 0=[]) :
    ∃ E : List (Mat (Fin p)), Residues.ordered E ∧
      (E.length:Int)*(((solutions p n).filter rr).length:Int)=tabulate p n false rows ∧
      (E.length:Int)*(((solutions (2*p) n).filter (oc p)).length:Int)=tabulate p n true rows := by
  obtain ⟨E,h,f⟩ := index_odd hp odd
  have e (o : Bool) := collect E f (Residues.nontrivial hp) n (by omega) o B be rows m u v
  refine ⟨E,h,?_,?_⟩
  · rw [ordinary,←e false]
    rfl
  · rw [obstruction odd n hn,←e true]
    rfl
end Weights
end
section
-- HexData
open Batches Embeddings Diagonals Sieve
namespace HexData
def words2 : List (List (Fin 2)) := [[0,0,0,0,0,0],[0,0,0,1,0,1],[0,0,1,0,1,0],[0,1,0,0,0,1],[0,1,0,1,0,0],[0,1,1,0,1,1],[1,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,1,0,1],[1,1,0,1,1,0],[1,1,1,1,1,1]]
def row0 : Row := ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],1,11,[(511,[0,1,2,3,4,5],[0,1,2,3,4,5])])
def row1 : Row := ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-4,-40,[(238,[0,1,5,2,4,3],[0,1,3,5,4,2]),(365,[0,1,2,5,4,3],[0,1,2,5,4,3]),(371,[0,1,2,5,3,4],[0,1,2,4,5,3]),(413,[0,1,2,4,5,3],[0,1,2,5,3,4])])
def row2 : Row := ([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],3,27,[(98,[0,3,5,4,1,2],[0,4,5,1,3,2]),(140,[0,1,4,3,5,2],[0,1,5,3,2,4]),(273,[0,1,2,5,4,3],[0,1,2,5,4,3])])
def row3 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],15,165,[(107,[0,1,4,5,2,3],[0,1,4,5,2,3]),(155,[0,1,4,2,5,3],[0,1,3,5,2,4]),(158,[0,2,4,1,5,3],[0,3,1,5,2,4]),(173,[2,0,1,4,5,3],[1,2,0,5,3,4]),(179,[2,0,1,4,3,5],[1,2,0,4,3,5]),(182,[4,2,0,1,5,3],[2,3,1,5,0,4]),(218,[0,2,4,3,5,1],[0,5,1,3,2,4]),(242,[4,2,0,3,5,1],[2,5,1,3,0,4]),(309,[2,3,0,1,4,5],[2,3,0,1,4,5]),(345,[0,2,3,4,5,1],[0,5,1,2,3,4]),(358,[4,2,3,0,1,5],[3,4,1,2,0,5]),(403,[2,0,3,4,1,5],[1,4,0,2,3,5]),(406,[2,4,3,0,1,5],[3,4,0,2,1,5]),(460,[4,5,2,3,0,1],[4,5,2,3,0,1]),(466,[4,2,5,3,0,1],[4,5,1,3,0,2])])
def row4 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-54,[(147,[1,0,2,4,3,5],[1,0,2,4,3,5]),(150,[1,4,2,0,3,5],[3,0,2,4,1,5]),(154,[0,1,4,2,5,3],[0,1,3,5,2,4]),(178,[4,1,0,2,5,3],[2,1,3,5,0,4]),(210,[1,4,2,5,3,0],[5,0,2,4,1,3]),(402,[4,1,5,2,0,3],[4,1,3,5,0,2])])
def row5 : Row := ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)],1,4,[(146,[0,1,4,2,5,3],[0,1,3,5,2,4])])
def row6 : Row := ([(0,1),(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],18,198,[(191,[0,1,3,2,4,5],[0,1,3,2,4,5]),(239,[0,1,3,4,2,5],[0,1,4,2,3,5]),(251,[0,1,3,4,5,2],[0,1,5,2,3,4]),(254,[0,4,3,1,5,2],[0,3,5,2,1,4]),(367,[0,1,4,3,2,5],[0,1,4,3,2,5]),(375,[0,4,1,3,2,5],[0,2,4,3,1,5]),(379,[0,1,4,3,5,2],[0,1,5,3,2,4]),(381,[0,4,1,3,5,2],[0,2,5,3,1,4]),(415,[0,1,4,2,3,5],[0,1,3,4,2,5]),(439,[4,0,1,3,2,5],[1,2,4,3,0,5]),(445,[4,0,1,3,5,2],[1,2,5,3,0,4]),(475,[0,1,4,5,3,2],[0,1,5,4,2,3]),(477,[0,4,1,5,3,2],[0,2,5,4,1,3]),(478,[0,4,5,1,3,2],[0,3,5,4,1,2]),(493,[4,0,1,5,3,2],[1,2,5,4,0,3]),(494,[4,0,5,1,3,2],[1,3,5,4,0,2]),(499,[4,0,1,5,2,3],[1,2,4,5,0,3]),(502,[4,5,0,1,3,2],[2,3,5,4,0,1])])
def row7 : Row := ([(0,1),(0,2),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-30,-300,[(45,[2,0,1,3,5,4],[1,2,0,3,5,4]),(51,[2,0,1,3,4,5],[1,2,0,3,4,5]),(99,[0,1,3,5,2,4],[0,1,4,2,5,3]),(102,[3,4,2,0,1,5],[3,4,2,0,1,5]),(105,[0,1,3,5,4,2],[0,1,5,2,4,3]),(106,[0,1,5,3,4,2],[0,1,5,3,4,2]),(114,[3,4,0,2,5,1],[2,5,3,0,1,4]),(141,[2,0,1,5,3,4],[1,2,0,4,5,3]),(142,[0,2,5,1,3,4],[0,3,1,4,5,2]),(153,[0,1,3,4,5,2],[0,1,5,2,3,4]),(156,[0,4,3,1,5,2],[0,3,5,2,1,4]),(166,[5,2,0,1,3,4],[2,3,1,4,5,0]),(172,[4,0,1,3,5,2],[1,2,5,3,0,4]),(202,[0,2,5,4,3,1],[0,5,1,4,3,2]),(204,[3,5,2,4,0,1],[4,5,2,0,3,1]),(226,[5,2,0,4,3,1],[2,5,1,4,3,0]),(275,[2,0,4,3,1,5],[1,4,0,3,2,5]),(277,[2,4,0,1,3,5],[2,3,0,4,1,5]),(281,[0,2,4,3,5,1],[0,5,1,3,2,4]),(293,[4,2,0,1,3,5],[2,3,1,4,0,5]),(305,[4,2,0,1,5,3],[2,3,1,5,0,4]),(329,[0,2,4,5,3,1],[0,5,1,4,2,3]),(332,[3,5,4,2,0,1],[4,5,3,0,2,1]),(337,[0,4,2,5,3,1],[0,5,2,4,1,3]),(338,[3,4,5,2,0,1],[4,5,3,0,1,2]),(354,[5,2,4,0,1,3],[3,4,1,5,2,0]),(356,[5,4,2,0,1,3],[3,4,2,5,1,0]),(396,[5,3,4,2,0,1],[4,5,3,1,2,0]),(401,[4,0,2,5,1,3],[1,4,2,5,0,3]),(404,[4,5,2,0,1,3],[3,4,2,5,0,1])])
def row8 : Row := ([(0,1),(0,2),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-42,-462,[(111,[0,1,3,4,2,5],[0,1,4,2,3,5]),(123,[0,1,3,4,5,2],[0,1,5,2,3,4]),(159,[0,1,3,2,4,5],[0,1,3,2,4,5]),(175,[1,0,2,3,4,5],[1,0,2,3,4,5]),(183,[3,1,0,2,4,5],[2,1,3,0,4,5]),(187,[1,0,2,3,5,4],[1,0,2,3,5,4]),(189,[3,1,0,2,5,4],[2,1,3,0,5,4]),(190,[1,3,2,0,5,4],[3,0,2,1,5,4]),(219,[0,1,3,5,4,2],[0,1,5,2,4,3]),(222,[0,5,3,1,4,2],[0,3,5,2,4,1]),(235,[1,0,2,5,3,4],[1,0,2,4,5,3]),(237,[3,1,0,5,2,4],[2,1,4,0,5,3]),(243,[3,1,0,5,4,2],[2,1,5,0,4,3]),(246,[3,5,0,1,4,2],[2,3,5,0,4,1]),(250,[1,3,2,4,5,0],[5,0,2,1,3,4]),(311,[3,4,1,0,2,5],[3,2,4,0,1,5]),(317,[3,4,1,0,5,2],[3,2,5,0,1,4]),(347,[0,1,5,3,4,2],[0,1,5,3,4,2]),(349,[0,5,1,3,4,2],[0,2,5,3,4,1]),(359,[1,3,4,2,0,5],[4,0,3,1,2,5]),(363,[1,0,5,2,3,4],[1,0,3,4,5,2]),(366,[3,1,5,0,2,4],[3,1,4,0,5,2]),(373,[1,5,0,2,3,4],[2,0,3,4,5,1]),(374,[3,5,1,0,2,4],[3,2,4,0,5,1]),(377,[1,3,4,2,5,0],[5,0,3,1,2,4]),(407,[3,1,4,2,0,5],[4,1,3,0,2,5]),(411,[1,0,5,3,2,4],[1,0,4,3,5,2]),(414,[1,3,5,0,2,4],[3,0,4,1,5,2]),(429,[5,0,1,3,4,2],[1,2,5,3,4,0]),(435,[5,0,1,3,2,4],[1,2,4,3,5,0]),(437,[5,1,0,2,3,4],[2,1,3,4,5,0]),(438,[5,3,1,0,2,4],[3,2,4,1,5,0]),(461,[3,4,1,5,0,2],[4,2,5,0,1,3]),(462,[3,4,5,1,0,2],[4,3,5,0,1,2]),(467,[3,1,4,5,0,2],[4,1,5,0,2,3]),(470,[3,5,4,1,0,2],[4,3,5,0,2,1]),(473,[1,3,4,5,2,0],[5,0,4,1,2,3]),(474,[1,3,5,4,2,0],[5,0,4,1,3,2]),(476,[1,5,3,4,2,0],[5,0,4,2,3,1]),(486,[5,3,4,1,0,2],[4,3,5,1,2,0]),(492,[5,1,3,4,2,0],[5,1,4,2,3,0]),(498,[5,3,1,4,2,0],[5,2,4,1,3,0])])
def row9 : Row := ([(0,1),(0,2),(0,5),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(39,[0,1,3,4,2,5],[0,1,4,2,3,5]),(57,[0,1,3,4,5,2],[0,1,5,2,3,4]),(201,[0,1,3,5,4,2],[0,1,5,2,4,3]),(330,[0,1,5,3,4,2],[0,1,5,3,4,2]),(340,[0,5,1,3,4,2],[0,2,5,3,4,1]),(420,[5,0,1,3,4,2],[1,2,5,3,4,0])])
def row10 : Row := ([(0,1),(0,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(91,[0,1,3,4,5,2],[0,1,5,2,3,4]),(171,[1,0,2,3,4,5],[1,0,2,3,4,5]),(181,[3,1,0,2,4,5],[2,1,3,0,4,5]),(310,[3,4,1,0,2,5],[3,2,4,0,1,5]),(454,[3,4,5,1,0,2],[4,3,5,0,1,2]),(472,[1,3,4,5,2,0],[5,0,4,1,2,3])])
def row11 : Row := ([(0,1),(0,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],18,180,[(25,[0,1,3,4,5,2],[0,1,5,2,3,4]),(35,[1,0,2,4,3,5],[1,0,2,4,3,5]),(37,[3,1,0,2,4,5],[2,1,3,0,4,5]),(38,[4,3,1,0,2,5],[3,2,4,1,0,5]),(41,[1,0,2,4,5,3],[1,0,2,5,3,4]),(49,[3,1,0,2,5,4],[2,1,3,0,5,4]),(73,[0,1,3,5,4,2],[0,1,5,2,4,3]),(74,[0,1,5,3,4,2],[0,1,5,3,4,2]),(137,[1,0,2,5,4,3],[1,0,2,5,4,3]),(164,[5,1,0,2,4,3],[2,1,3,5,4,0]),(200,[1,3,4,5,2,0],[5,0,4,1,2,3]),(276,[3,5,1,0,2,4],[3,2,4,0,5,1]),(292,[5,3,1,0,2,4],[3,2,4,1,5,0]),(322,[4,3,5,1,0,2],[4,3,5,1,0,2]),(324,[4,5,3,1,0,2],[4,3,5,2,0,1]),(328,[1,3,5,4,2,0],[5,0,4,1,3,2]),(336,[1,5,3,4,2,0],[5,0,4,2,3,1]),(388,[5,4,3,1,0,2],[4,3,5,2,1,0])])
def row12 : Row := ([(0,1),(0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-54,[(9,[0,1,3,4,5,2],[0,1,5,2,3,4]),(33,[2,0,1,3,4,5],[1,2,0,3,4,5]),(36,[4,2,0,1,3,5],[2,3,1,4,0,5]),(72,[0,2,4,5,3,1],[0,5,1,4,2,3]),(260,[4,5,2,0,1,3],[3,4,2,5,0,1]),(320,[3,4,5,2,0,1],[4,5,3,0,1,2])])
def row13 : Row := ([(0,1),(0,2),(1,4),(2,5),(3,4),(3,5),(4,5)],6,36,[(1,[1,0,2,5,3,4],[1,0,2,4,5,3]),(4,[3,4,1,0,2,5],[3,2,4,0,1,5]),(8,[0,1,4,3,5,2],[0,1,5,3,2,4]),(32,[4,1,0,2,5,3],[2,1,3,5,0,4]),(64,[1,4,3,5,2,0],[5,0,4,2,1,3]),(256,[5,3,4,1,0,2],[4,3,5,1,2,0])])
def row14 : Row := ([(0,1),(0,3),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],42,462,[(47,[0,1,4,2,3,5],[0,1,3,4,2,5]),(55,[2,3,0,1,4,5],[2,3,0,1,4,5]),(59,[0,1,4,2,5,3],[0,1,3,5,2,4]),(61,[2,3,0,1,5,4],[2,3,0,1,5,4]),(103,[0,3,2,4,1,5],[0,4,2,1,3,5]),(118,[2,5,0,1,4,3],[2,3,0,5,4,1]),(121,[0,3,2,4,5,1],[0,5,2,1,3,4]),(122,[0,3,4,2,5,1],[0,5,3,1,2,4]),(143,[0,1,4,3,2,5],[0,1,4,3,2,5]),(167,[3,0,1,4,2,5],[1,2,4,0,3,5]),(185,[3,0,1,4,5,2],[1,2,5,0,3,4]),(188,[4,3,0,1,5,2],[2,3,5,1,0,4]),(203,[0,1,4,5,2,3],[0,1,4,5,2,3]),(205,[2,3,0,5,1,4],[2,4,0,1,5,3]),(217,[0,3,2,5,4,1],[0,5,2,1,4,3]),(220,[0,5,2,3,4,1],[0,5,2,3,4,1]),(227,[3,0,1,5,2,4],[1,2,4,0,5,3]),(233,[3,0,1,5,4,2],[1,2,5,0,4,3]),(279,[2,4,3,0,1,5],[3,4,0,2,1,5]),(283,[0,1,5,2,4,3],[0,1,3,5,4,2]),(295,[4,2,3,0,1,5],[3,4,1,2,0,5]),(313,[4,2,3,0,5,1],[3,5,1,2,0,4]),(331,[0,1,5,4,2,3],[0,1,4,5,3,2]),(334,[2,3,5,0,1,4],[3,4,0,1,5,2]),(341,[0,5,1,4,2,3],[0,2,4,5,3,1]),(342,[2,5,3,0,1,4],[3,4,0,2,5,1]),(346,[0,3,5,2,4,1],[0,5,3,1,4,2]),(348,[0,5,3,2,4,1],[0,5,3,2,4,1]),(362,[3,0,5,1,4,2],[1,3,5,0,4,2]),(372,[3,5,0,1,4,2],[2,3,5,0,4,1]),(398,[3,2,5,0,1,4],[3,4,1,0,5,2]),(421,[5,0,1,4,2,3],[1,2,4,5,3,0]),(422,[5,2,3,0,1,4],[3,4,1,2,5,0]),(428,[5,0,3,2,4,1],[1,5,3,2,4,0]),(433,[5,0,1,4,3,2],[1,2,5,4,3,0]),(436,[5,3,0,1,4,2],[2,3,5,1,4,0]),(457,[4,2,3,5,0,1],[4,5,1,2,0,3]),(458,[4,2,5,3,0,1],[4,5,1,3,0,2]),(465,[4,3,2,5,0,1],[4,5,2,1,0,3]),(468,[4,5,2,3,0,1],[4,5,2,3,0,1]),(482,[5,2,4,3,0,1],[4,5,1,3,2,0]),(484,[5,4,2,3,0,1],[4,5,2,3,1,0])])
def row15 : Row := ([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-24,-264,[(27,[0,1,4,2,5,3],[0,1,3,5,2,4]),(43,[1,0,3,2,4,5],[1,0,3,2,4,5]),(53,[2,3,0,1,4,5],[2,3,0,1,4,5]),(54,[2,4,1,0,3,5],[3,2,0,4,1,5]),(75,[0,1,4,5,2,3],[0,1,4,5,2,3]),(89,[0,3,2,4,5,1],[0,5,2,1,3,4]),(90,[0,3,4,2,5,1],[0,5,3,1,2,4]),(139,[1,0,3,4,2,5],[1,0,4,2,3,5]),(163,[3,0,1,4,2,5],[1,2,4,0,3,5]),(165,[4,1,0,3,2,5],[2,1,4,3,0,5]),(169,[3,0,1,4,5,2],[1,2,5,0,3,4]),(177,[4,1,0,3,5,2],[2,1,5,3,0,4]),(180,[4,3,0,1,5,2],[2,3,5,1,0,4]),(216,[1,4,2,5,3,0],[5,0,2,4,1,3]),(278,[2,4,3,0,1,5],[3,4,0,2,1,5]),(294,[4,2,3,0,1,5],[3,4,1,2,0,5]),(308,[4,5,1,0,3,2],[3,2,5,4,0,1]),(326,[2,4,5,1,0,3],[4,3,0,5,1,2]),(344,[1,4,5,2,3,0],[5,0,3,4,1,2]),(390,[4,2,5,1,0,3],[4,3,1,5,0,2]),(450,[4,2,5,3,0,1],[4,5,1,3,0,2]),(452,[4,5,2,3,0,1],[4,5,2,3,0,1]),(456,[3,2,4,5,1,0],[5,4,1,0,2,3]),(464,[3,4,2,5,1,0],[5,4,2,0,1,3])])
def row16 : Row := ([(0,1),(0,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-96,[(3,[1,0,3,4,2,5],[1,0,4,2,3,5]),(6,[2,4,3,0,1,5],[3,4,0,2,1,5]),(10,[0,1,5,2,4,3],[0,1,3,5,4,2]),(20,[2,5,1,0,3,4],[3,2,0,4,5,1]),(24,[0,3,4,2,5,1],[0,5,3,1,2,4]),(48,[4,3,0,1,5,2],[2,3,5,1,0,4]),(80,[1,5,2,4,3,0],[5,0,2,4,3,1]),(129,[3,0,1,5,2,4],[1,2,4,0,5,3]),(160,[5,1,0,3,4,2],[2,1,5,3,4,0]),(192,[3,4,2,5,1,0],[5,4,2,0,1,3]),(258,[4,2,5,1,0,3],[4,3,1,5,0,2]),(384,[5,2,4,3,0,1],[4,5,1,3,2,0])])
def row17 : Row := ([(0,1),(0,4),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],3,33,[(124,[0,4,2,3,5,1],[0,5,2,3,1,4]),(271,[0,1,4,2,3,5],[0,1,3,4,2,5]),(481,[4,0,1,5,2,3],[1,2,4,5,0,3])])
def row18 : Row := ([(0,1),(0,4),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)],-3,-27,[(108,[0,4,2,3,5,1],[0,5,2,3,1,4]),(269,[0,1,4,2,3,5],[0,1,3,4,2,5]),(353,[4,0,1,5,2,3],[1,2,4,5,0,3])])
def row19 : Row := ([(0,1),(0,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(11,[0,1,5,2,3,4],[0,1,3,4,5,2]),(52,[2,4,0,1,5,3],[2,3,0,5,1,4]),(88,[0,4,2,3,5,1],[0,5,2,3,1,4]),(161,[4,0,1,5,2,3],[1,2,4,5,0,3]),(262,[2,3,4,0,1,5],[3,4,0,1,2,5]),(448,[5,2,3,4,0,1],[4,5,1,2,3,0])])
def row20 : Row := ([(0,1),(0,4),(1,5),(2,3),(2,4),(3,5),(4,5)],3,6,[(2,[0,1,5,3,2,4],[0,1,4,3,5,2]),(16,[0,4,2,3,5,1],[0,5,2,3,1,4]),(128,[4,0,1,5,3,2],[1,2,5,4,0,3])])
def row21 : Row := ([(0,1),(0,5),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)],12,96,[(19,[0,1,2,4,3,5],[0,1,2,4,3,5]),(50,[4,2,1,0,5,3],[3,2,1,5,0,4]),(82,[0,5,2,4,3,1],[0,5,2,4,3,1]),(134,[2,4,3,1,0,5],[4,3,0,2,1,5]),(138,[1,0,5,2,4,3],[1,0,3,5,4,2]),(145,[2,1,0,5,3,4],[2,1,0,4,5,3]),(148,[2,5,0,1,3,4],[2,3,0,4,5,1]),(152,[1,2,4,3,5,0],[5,0,1,3,2,4]),(162,[5,0,1,2,4,3],[1,2,3,5,4,0]),(194,[2,4,3,5,0,1],[4,5,0,2,1,3]),(274,[4,2,5,0,1,3],[3,4,1,5,0,2]),(400,[5,2,4,3,1,0],[5,4,1,3,2,0])])
def row22 : Row := ([(0,1),(0,5),(1,2),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)],12,108,[(13,[0,1,2,3,4,5],[0,1,2,3,4,5]),(44,[3,2,1,0,5,4],[3,2,1,0,5,4]),(76,[0,5,3,4,2,1],[0,5,4,2,3,1]),(97,[2,1,0,5,3,4],[2,1,0,4,5,3]),(100,[3,5,0,1,2,4],[2,3,4,0,5,1]),(104,[1,2,3,4,5,0],[5,0,1,2,3,4]),(261,[3,4,2,1,0,5],[4,3,2,0,1,5]),(265,[1,0,5,3,4,2],[1,0,5,3,4,2]),(268,[3,4,5,0,1,2],[3,4,5,0,1,2]),(289,[5,0,1,2,3,4],[1,2,3,4,5,0]),(321,[2,3,4,5,0,1],[4,5,0,1,2,3]),(352,[5,3,4,2,1,0],[5,4,3,1,2,0])])
def row23 : Row := ([(0,1),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-132,[(15,[0,1,4,2,3,5],[0,1,3,4,2,5]),(60,[2,4,1,0,5,3],[3,2,0,5,1,4]),(92,[0,5,2,3,4,1],[0,5,2,3,4,1]),(116,[2,5,0,1,4,3],[2,3,0,5,4,1]),(120,[1,4,2,3,5,0],[5,0,2,3,1,4]),(225,[4,1,0,5,2,3],[2,1,4,5,0,3]),(263,[2,3,4,1,0,5],[4,3,0,1,2,5]),(267,[1,0,5,2,3,4],[1,0,3,4,5,2]),(270,[2,3,5,0,1,4],[3,4,0,1,5,2]),(417,[5,0,1,4,2,3],[1,2,4,5,3,0]),(449,[4,2,3,5,0,1],[4,5,1,2,0,3]),(480,[5,2,3,4,1,0],[5,4,1,2,3,0])])
def row24 : Row := ([(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-9,-99,[(255,[0,2,1,3,4,5],[0,2,1,3,4,5]),(383,[0,2,3,1,4,5],[0,3,1,2,4,5]),(447,[2,0,3,1,4,5],[1,3,0,2,4,5]),(479,[0,2,3,4,1,5],[0,4,1,2,3,5]),(495,[2,0,3,4,1,5],[1,4,0,2,3,5]),(503,[2,3,0,4,1,5],[2,4,0,1,3,5]),(507,[2,0,3,4,5,1],[1,5,0,2,3,4]),(509,[2,3,0,4,5,1],[2,5,0,1,3,4]),(510,[2,3,4,0,5,1],[3,5,0,1,2,4])])
def row25 : Row := ([(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],24,240,[(109,[0,2,1,5,3,4],[0,2,1,4,5,3]),(110,[0,2,5,1,3,4],[0,3,1,4,5,2]),(115,[0,2,1,5,4,3],[0,2,1,5,4,3]),(157,[0,2,1,3,5,4],[0,2,1,3,5,4]),(174,[2,0,3,1,5,4],[1,3,0,2,5,4]),(206,[0,4,5,2,1,3],[0,4,3,5,1,2]),(230,[5,4,0,2,1,3],[2,4,3,5,1,0]),(234,[2,0,3,4,5,1],[1,5,0,2,3,4]),(236,[5,2,0,4,3,1],[2,5,1,4,3,0]),(285,[0,4,2,1,5,3],[0,3,2,5,1,4]),(301,[4,0,2,1,5,3],[1,3,2,5,0,4]),(307,[4,0,2,1,3,5],[1,3,2,4,0,5]),(333,[0,4,2,5,1,3],[0,4,2,5,1,3]),(339,[0,2,4,5,1,3],[0,4,1,5,2,3]),(355,[2,0,4,3,1,5],[1,4,0,3,2,5]),(357,[2,4,0,3,1,5],[2,4,0,3,1,5]),(361,[2,0,4,3,5,1],[1,5,0,3,2,4]),(364,[5,2,4,0,3,1],[3,5,1,4,2,0]),(369,[2,4,0,3,5,1],[2,5,0,3,1,4]),(370,[5,4,2,0,3,1],[3,5,2,4,1,0]),(397,[4,0,2,5,1,3],[1,4,2,5,0,3]),(405,[4,2,0,3,1,5],[2,4,1,3,0,5]),(409,[2,0,4,5,3,1],[1,5,0,4,2,3]),(412,[2,5,4,0,3,1],[3,5,0,4,2,1])])
def row26 : Row := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],-6,-42,[(17,[0,2,1,4,5,3],[0,2,1,5,3,4]),(34,[3,0,2,1,4,5],[1,3,2,0,4,5]),(66,[0,3,5,4,1,2],[0,4,5,1,3,2]),(132,[5,3,0,2,1,4],[2,4,3,1,5,0]),(136,[2,0,3,5,4,1],[1,5,0,2,4,3]),(272,[4,5,3,0,2,1],[3,5,4,2,0,1])])
def row27 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-3,-33,[(30,[0,2,4,1,5,3],[0,3,1,5,2,4]),(240,[4,2,0,3,5,1],[2,5,1,3,0,4]),(387,[2,0,3,4,1,5],[1,4,0,2,3,5])])
def row28 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(3,5),(4,5)],-3,-24,[(12,[0,2,4,1,5,3],[0,3,1,5,2,4]),(96,[4,2,0,3,5,1],[2,5,1,3,0,4]),(257,[2,0,3,5,1,4],[1,4,0,2,5,3])])
def row29 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,54,[(22,[1,4,2,0,3,5],[3,0,2,4,1,5]),(26,[0,2,4,1,5,3],[0,3,1,5,2,4]),(131,[2,0,3,4,1,5],[1,4,0,2,3,5]),(176,[4,2,0,3,5,1],[2,5,1,3,0,4]),(208,[2,4,1,5,3,0],[5,2,0,4,1,3]),(386,[4,1,5,2,0,3],[4,1,3,5,0,2])])
def row30 : Row := ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)],-3,-9,[(18,[0,2,4,1,5,3],[0,3,1,5,2,4]),(130,[2,0,3,4,1,5],[1,4,0,2,3,5]),(144,[4,2,0,3,5,1],[2,5,1,3,0,4])])
def row31 : Row := ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-30,-330,[(63,[0,2,3,1,4,5],[0,3,1,2,4,5]),(119,[0,4,1,3,2,5],[0,2,4,3,1,5]),(125,[0,4,1,3,5,2],[0,2,5,3,1,4]),(126,[0,4,3,1,5,2],[0,3,5,2,1,4]),(207,[0,2,3,4,1,5],[0,4,1,2,3,5]),(221,[0,4,1,5,3,2],[0,2,5,4,1,3]),(231,[3,2,0,4,1,5],[2,4,1,0,3,5]),(249,[3,2,0,4,5,1],[2,5,1,0,3,4]),(252,[3,4,0,2,5,1],[2,5,3,0,1,4]),(287,[0,2,4,1,3,5],[0,3,1,4,2,5]),(303,[2,0,4,1,3,5],[1,3,0,4,2,5]),(315,[2,0,4,1,5,3],[1,3,0,5,2,4]),(335,[0,2,4,3,1,5],[0,4,1,3,2,5]),(343,[0,4,2,3,1,5],[0,4,2,3,1,5]),(350,[0,4,5,1,3,2],[0,3,5,4,1,2]),(378,[3,2,4,0,5,1],[3,5,1,0,2,4]),(380,[3,4,2,0,5,1],[3,5,2,0,1,4]),(399,[2,0,4,3,1,5],[1,4,0,3,2,5]),(423,[4,0,2,3,1,5],[1,4,2,3,0,5]),(430,[4,0,5,1,3,2],[1,3,5,4,0,2]),(441,[4,0,2,3,5,1],[1,5,2,3,0,4]),(444,[4,3,2,0,5,1],[3,5,2,1,0,4]),(459,[2,0,4,5,1,3],[1,4,0,5,2,3]),(469,[2,4,0,5,1,3],[2,4,0,5,1,3]),(483,[4,0,2,5,1,3],[1,4,2,5,0,3]),(485,[4,2,0,5,1,3],[2,4,1,5,0,3]),(489,[4,0,2,5,3,1],[1,5,2,4,0,3]),(490,[4,0,5,2,3,1],[1,5,3,4,0,2]),(497,[4,2,0,5,3,1],[2,5,1,4,0,3]),(500,[4,5,0,2,3,1],[2,5,3,4,0,1])])
def row32 : Row := ([(0,2),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,60,[(14,[0,2,5,1,3,4],[0,3,1,4,5,2]),(28,[0,4,3,1,5,2],[0,3,5,2,1,4]),(112,[3,4,0,2,5,1],[2,5,3,0,1,4]),(224,[5,2,0,4,3,1],[2,5,1,4,3,0]),(259,[2,0,4,3,1,5],[1,4,0,3,2,5]),(385,[4,0,2,5,1,3],[1,4,2,5,0,3])])
def row33 : Row := ([(0,2),(0,4),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)],12,108,[(21,[1,4,0,2,3,5],[2,0,3,4,1,5]),(42,[2,0,4,1,5,3],[1,3,0,5,2,4]),(67,[0,2,3,5,1,4],[0,4,1,2,5,3]),(70,[1,5,3,2,0,4],[4,0,3,2,5,1]),(81,[0,4,1,5,3,2],[0,2,5,4,1,3]),(133,[3,2,0,4,1,5],[2,4,1,0,3,5]),(168,[4,0,2,3,5,1],[1,5,2,3,0,4]),(196,[3,5,1,4,0,2],[4,2,5,0,3,1]),(280,[2,3,5,1,4,0],[5,3,0,1,4,2]),(290,[5,1,4,0,2,3],[3,1,4,5,2,0]),(304,[5,3,2,0,4,1],[3,5,2,1,4,0]),(392,[4,1,5,3,2,0],[5,1,4,3,0,2])])
def row34 : Row := ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],24,264,[(31,[0,2,3,1,4,5],[0,3,1,2,4,5]),(62,[1,3,2,0,5,4],[3,0,2,1,5,4]),(79,[0,2,3,4,1,5],[0,4,1,2,3,5]),(93,[0,5,1,3,4,2],[0,2,5,3,4,1]),(94,[0,5,3,1,4,2],[0,3,5,2,4,1]),(117,[1,5,0,2,3,4],[2,0,3,4,5,1]),(229,[3,2,0,5,1,4],[2,4,1,0,5,3]),(241,[3,2,0,5,4,1],[2,5,1,0,4,3]),(244,[3,5,0,2,4,1],[2,5,3,0,4,1]),(248,[2,3,1,4,5,0],[5,2,0,1,3,4]),(286,[1,3,5,0,2,4],[3,0,4,1,5,2]),(299,[2,0,5,1,3,4],[1,3,0,4,5,2]),(302,[3,1,5,0,2,4],[3,1,4,0,5,2]),(316,[3,4,2,0,5,1],[3,5,2,0,1,4]),(327,[1,3,4,2,0,5],[4,0,3,1,2,5]),(376,[2,3,4,1,5,0],[5,3,0,1,2,4]),(391,[3,1,4,2,0,5],[4,1,3,0,2,5]),(395,[2,0,5,3,1,4],[1,4,0,3,5,2]),(419,[5,0,2,3,1,4],[1,4,2,3,5,0]),(425,[5,0,2,3,4,1],[1,5,2,3,4,0]),(451,[3,1,4,5,0,2],[4,1,5,0,2,3]),(453,[3,4,1,5,0,2],[4,2,5,0,1,3]),(488,[5,1,3,4,2,0],[5,1,4,2,3,0]),(496,[5,3,1,4,2,0],[5,2,4,1,3,0])])
def row35 : Row := ([(0,2),(0,5),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],6,60,[(7,[0,2,4,3,1,5],[0,4,1,3,2,5]),(56,[3,4,2,0,5,1],[3,5,2,0,1,4]),(84,[0,5,1,3,4,2],[0,2,5,3,4,1]),(193,[4,2,0,5,1,3],[2,4,1,5,0,3]),(266,[2,0,5,1,3,4],[1,3,0,4,5,2]),(416,[5,0,2,4,3,1],[1,5,2,4,3,0])])
def row36 : Row := ([(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],18,198,[(127,[0,3,1,2,4,5],[0,2,3,1,4,5]),(223,[0,3,1,4,2,5],[0,2,4,1,3,5]),(247,[1,3,0,4,2,5],[2,0,4,1,3,5]),(253,[1,3,0,4,5,2],[2,0,5,1,3,4]),(319,[1,2,3,0,4,5],[3,0,1,2,4,5]),(351,[0,3,4,1,2,5],[0,3,4,1,2,5]),(382,[1,3,4,0,5,2],[3,0,5,1,2,4]),(431,[3,0,4,1,2,5],[1,3,4,0,2,5]),(443,[3,0,4,1,5,2],[1,3,5,0,2,4]),(446,[3,1,4,0,5,2],[3,1,5,0,2,4]),(463,[1,2,3,4,0,5],[4,0,1,2,3,5]),(471,[1,3,2,4,0,5],[4,0,2,1,3,5]),(487,[3,1,2,4,0,5],[4,1,2,0,3,5]),(491,[3,0,4,5,1,2],[1,4,5,0,2,3]),(501,[3,4,0,5,1,2],[2,4,5,0,1,3]),(505,[3,1,2,4,5,0],[5,1,2,0,3,4]),(506,[3,1,4,2,5,0],[5,1,3,0,2,4]),(508,[3,4,1,2,5,0],[5,2,3,0,1,4])])
def row37 : Row := ([(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-2,-22,[(215,[0,3,1,4,2,5],[0,2,4,1,3,5]),(442,[3,0,4,1,5,2],[1,3,5,0,2,4])])
def row38 : Row := ([(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)],6,60,[(151,[0,3,1,4,2,5],[0,2,4,1,3,5]),(186,[3,0,4,1,5,2],[1,3,5,0,2,4]),(211,[0,3,1,5,2,4],[0,2,4,1,5,3]),(214,[0,5,1,3,2,4],[0,2,4,3,5,1]),(410,[3,0,5,1,4,2],[1,3,5,0,4,2]),(434,[5,0,3,1,4,2],[1,3,5,2,4,0])])
def row39 : Row := ([(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-18,-180,[(29,[0,3,1,2,5,4],[0,2,3,1,5,4]),(46,[1,2,4,0,3,5],[3,0,1,4,2,5]),(77,[0,3,1,5,2,4],[0,2,4,1,5,3]),(78,[0,3,5,1,2,4],[0,3,4,1,5,2]),(101,[1,3,0,4,2,5],[2,0,4,1,3,5]),(113,[1,3,0,4,5,2],[2,0,5,1,3,4]),(228,[5,4,0,3,1,2],[2,4,5,3,1,0]),(232,[3,1,2,5,4,0],[5,1,2,0,4,3]),(284,[1,5,3,0,4,2],[3,0,5,2,4,1]),(291,[4,0,3,1,2,5],[1,3,4,2,0,5]),(297,[4,0,3,1,5,2],[1,3,5,2,0,4]),(300,[5,1,3,0,4,2],[3,1,5,2,4,0]),(323,[1,2,5,4,0,3],[4,0,1,5,3,2]),(325,[1,5,2,4,0,3],[4,0,2,5,3,1]),(360,[3,1,5,2,4,0],[5,1,3,0,4,2]),(368,[3,5,1,2,4,0],[5,2,3,0,4,1]),(389,[5,1,2,4,0,3],[4,1,2,5,3,0]),(393,[4,0,3,5,1,2],[1,4,5,2,0,3])])
def row40 : Row := ([(0,3),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)],-6,-54,[(83,[0,3,1,5,2,4],[0,2,4,1,5,3]),(149,[1,3,0,4,2,5],[2,0,4,1,3,5]),(170,[3,0,4,1,5,2],[1,3,5,0,2,4]),(198,[1,5,2,3,0,4],[4,0,2,3,5,1]),(306,[5,1,3,0,4,2],[3,1,5,2,4,0]),(408,[3,1,5,2,4,0],[5,1,3,0,4,2])])
def row41 : Row := ([(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],2,20,[(69,[0,3,1,5,2,4],[0,2,4,1,5,3]),(296,[4,0,3,1,5,2],[1,3,5,2,0,4])])
def row42 : Row := ([(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,5),(4,5)],-6,-48,[(5,[1,3,0,4,2,5],[2,0,4,1,3,5]),(40,[4,0,3,1,5,2],[1,3,5,2,0,4]),(65,[0,3,1,5,2,4],[0,2,4,1,5,3]),(68,[1,5,2,4,0,3],[4,0,2,5,3,1]),(264,[3,1,5,2,4,0],[5,1,3,0,4,2]),(288,[5,1,3,0,4,2],[3,1,5,2,4,0])])
def row43 : Row := ([(0,3),(0,5),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(71,[0,3,2,4,1,5],[0,4,2,1,3,5]),(85,[0,5,1,4,2,3],[0,2,4,5,3,1]),(197,[2,3,0,5,1,4],[2,4,0,1,5,3]),(298,[3,0,5,1,4,2],[1,3,5,0,4,2]),(312,[4,2,3,0,5,1],[3,5,1,2,0,4]),(424,[5,0,3,2,4,1],[1,5,3,2,4,0])])
def row44 : Row := ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],-6,-66,[(95,[0,4,1,2,3,5],[0,2,3,4,1,5]),(245,[1,4,0,5,2,3],[2,0,4,5,1,3]),(318,[1,2,4,0,5,3],[3,0,1,5,2,4]),(427,[4,0,5,1,2,3],[1,3,4,5,0,2]),(455,[1,2,3,4,0,5],[4,0,1,2,3,5]),(504,[4,1,2,3,5,0],[5,1,2,3,0,4])])
def row45 : Row := ([(0,4),(0,5),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)],-12,-120,[(23,[0,4,2,1,3,5],[0,3,2,4,1,5]),(58,[1,2,4,0,5,3],[3,0,1,5,2,4]),(86,[0,5,2,1,3,4],[0,3,2,4,5,1]),(135,[2,1,3,4,0,5],[4,1,0,2,3,5]),(184,[4,2,1,3,5,0],[5,2,1,3,0,4]),(195,[2,1,3,5,0,4],[4,1,0,2,5,3]),(209,[2,4,0,5,3,1],[2,5,0,4,1,3]),(212,[2,5,0,4,3,1],[2,5,0,4,3,1]),(282,[1,2,5,0,4,3],[3,0,1,5,4,2]),(394,[4,0,5,2,1,3],[1,4,3,5,0,2]),(418,[5,0,4,2,1,3],[1,4,3,5,2,0]),(432,[5,2,1,3,4,0],[5,2,1,3,4,0])])
def row46 : Row := ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)],6,66,[(87,[0,4,1,3,2,5],[0,2,4,3,1,5]),(199,[1,3,2,4,0,5],[4,0,2,1,3,5]),(213,[1,4,0,5,2,3],[2,0,4,5,1,3]),(314,[3,1,4,0,5,2],[3,1,5,0,2,4]),(426,[4,0,5,1,3,2],[1,3,5,4,0,2]),(440,[4,1,3,2,5,0],[5,1,3,2,0,4])])
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
theorem row0_ok : check 6 words2 row0 := by decide +kernel
theorem row1_ok : check 6 words2 row1 := by decide +kernel
theorem row2_ok : check 6 words2 row2 := by decide +kernel
theorem row3_ok : check 6 words2 row3 := by decide +kernel
theorem row4_ok : check 6 words2 row4 := by decide +kernel
theorem row5_ok : check 6 words2 row5 := by decide +kernel
theorem row6_ok : check 6 words2 row6 := by decide +kernel
theorem row7_ok : check 6 words2 row7 := by decide +kernel
theorem row8_ok : check 6 words2 row8 := by decide +kernel
theorem row9_ok : check 6 words2 row9 := by decide +kernel
theorem row10_ok : check 6 words2 row10 := by decide +kernel
theorem row11_ok : check 6 words2 row11 := by decide +kernel
theorem row12_ok : check 6 words2 row12 := by decide +kernel
theorem row13_ok : check 6 words2 row13 := by decide +kernel
theorem row14_ok : check 6 words2 row14 := by decide +kernel
theorem row15_ok : check 6 words2 row15 := by decide +kernel
theorem row16_ok : check 6 words2 row16 := by decide +kernel
theorem row17_ok : check 6 words2 row17 := by decide +kernel
theorem row18_ok : check 6 words2 row18 := by decide +kernel
theorem row19_ok : check 6 words2 row19 := by decide +kernel
theorem row20_ok : check 6 words2 row20 := by decide +kernel
theorem row21_ok : check 6 words2 row21 := by decide +kernel
theorem row22_ok : check 6 words2 row22 := by decide +kernel
theorem row23_ok : check 6 words2 row23 := by decide +kernel
theorem row24_ok : check 6 words2 row24 := by decide +kernel
theorem row25_ok : check 6 words2 row25 := by decide +kernel
theorem row26_ok : check 6 words2 row26 := by decide +kernel
theorem row27_ok : check 6 words2 row27 := by decide +kernel
theorem row28_ok : check 6 words2 row28 := by decide +kernel
theorem row29_ok : check 6 words2 row29 := by decide +kernel
theorem row30_ok : check 6 words2 row30 := by decide +kernel
theorem row31_ok : check 6 words2 row31 := by decide +kernel
theorem row32_ok : check 6 words2 row32 := by decide +kernel
theorem row33_ok : check 6 words2 row33 := by decide +kernel
theorem row34_ok : check 6 words2 row34 := by decide +kernel
theorem row35_ok : check 6 words2 row35 := by decide +kernel
theorem row36_ok : check 6 words2 row36 := by decide +kernel
theorem row37_ok : check 6 words2 row37 := by decide +kernel
theorem row38_ok : check 6 words2 row38 := by decide +kernel
theorem row39_ok : check 6 words2 row39 := by decide +kernel
theorem row40_ok : check 6 words2 row40 := by decide +kernel
theorem row41_ok : check 6 words2 row41 := by decide +kernel
theorem row42_ok : check 6 words2 row42 := by decide +kernel
theorem row43_ok : check 6 words2 row43 := by decide +kernel
theorem row44_ok : check 6 words2 row44 := by decide +kernel
theorem row45_ok : check 6 words2 row45 := by decide +kernel
theorem row46_ok : check 6 words2 row46 := by decide +kernel
def table : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46]
theorem checked : table.all (check 6 words2) := by
  simp only [table,List.all_cons,List.all_nil,Bool.true_and,row0_ok,row1_ok,row2_ok,row3_ok,row4_ok,row5_ok,row6_ok,row7_ok,row8_ok,row9_ok,row10_ok,row11_ok,row12_ok,row13_ok,row14_ok,row15_ok,row16_ok,row17_ok,row18_ok,row19_ok,row20_ok,row21_ok,row22_ok,row23_ok,row24_ok,row25_ok,row26_ok,row27_ok,row28_ok,row29_ok,row30_ok,row31_ok,row32_ok,row33_ok,row34_ok,row35_ok,row36_ok,row37_ok,row38_ok,row39_ok,row40_ok,row41_ok,row42_ok,row43_ok,row44_ok,row45_ok,row46_ok]
theorem first : binary 6=words2 := by decide +kernel
theorem size : table.length=47 ∧ (table.flatMap keys).length=511 := by decide +kernel
theorem distinct : (table.map Prod.fst).Nodup := by decide +kernel
theorem complete : mask (0::table.flatMap keys)=2^512-1 := by decide +kernel
theorem raw : (List.range 512).map (cuts 6)=subsets (testList 6) := by decide +kernel
end HexData
end
section
-- HexRows
open Cuts Embeddings Strata Diagonals Sieve Batches HexData Weights Residues GraphMass
namespace HexRows
variable {p : Nat} [NeZero p]
theorem positions :
    (List.range 512).Perm (0::table.flatMap keys) :=
  coverage _ 512 (by rw [List.length_cons,size.2]) complete
theorem labelled :
    ((0::table.flatMap keys).map (cuts 6)).Perm (subsets (testList 6)) := by
  rw [←raw]
  exact positions.symm.map _
theorem representatives (hp : prime p) (odd : p%2=1) (row : Row) (m : row ∈ table) :
    realizes (Fin p) 6 row.1 (H (Fin p) 6 row.1) := by
  have ok := List.all_eq_true.mp checked _ m
  obtain ⟨E,_,f⟩ := index_odd hp odd
  rcases row with ⟨t,a,b,l⟩
  cases l with
  | nil => contradiction
  | cons u v =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,_,r,e,_⟩ := tested E f (nontrivial hp) 6 (by decide) t _ u (ok.2 u (by simp))
    change realizes (Fin p) 6 t (H (Fin p) 6 t)
    rw [e]
    exact r
theorem normalized (hp : prime p) (odd : p%2=1) :
    ∃ E : List (Mat (Fin p)), ordered E ∧
      (E.length:Int)*(((solutions p 6).filter rr).length:Int)=tabulate p 6 false table ∧
      (E.length:Int)*(((solutions (2*p) 6).filter (oc p)).length:Int)=tabulate p 6 true table := by
  exact Weights.original hp odd 6 (by decide) words2 first table checked labelled (by decide +kernel)
theorem counts (hp : prime p) (odd : p%2=1) :
    (p:Int)*((p:Int)^2-1)*(((solutions p 6).filter rr).length:Int)=2*tabulate p 6 false table ∧
    (p:Int)*((p:Int)^2-1)*(((solutions (2*p) 6).filter (oc p)).length:Int)=2*tabulate p 6 true table := by
  obtain ⟨E,h,r,o⟩ := normalized hp odd
  rw [←h.2.2,←r,←o,Int.mul_assoc,Int.mul_assoc 2 (E.length:Int)]
  exact ⟨rfl,rfl⟩
end HexRows
end
section
-- CutBits
open Embeddings Batches Diagonals Sieve
namespace CutBits
theorem stable (k m : Nat) (s : Graph) (h : s.length≤m) :
    select (2^m+k) s = select k s := by
  induction s with
  | nil => rfl
  | cons d t ih =>
    rw [List.length_cons] at h
    rw [select,select,Nat.testBit_two_pow_add_gt h,ih (by omega)]
theorem enumeration (s : Graph) :
    (List.range (2^s.length)).map (fun k => select k s) = subsets s := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two,List.range_add,List.map_append,
      List.map_map,subsets,←ih,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro k t
      rw [select,Nat.testBit_lt_two_pow (List.mem_range.mp t)]
      rfl
    · apply List.map_congr_left
      intro k t
      simp only [Function.comp_apply]
      rw [select,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (List.mem_range.mp t),
        stable k _ s (by omega)]
      rfl
abbrev Tag := (Nat × Nat) × Nat
def tags : Graph → List Tag
  | [] => []
  | d::s => (d,s.length)::tags s
theorem indexed (k : Nat) (s : Graph) :
    select k s = ((tags s).filter (fun d => k.testBit d.2)).map Prod.fst := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [select,tags,List.filter_cons]
    simp only [ih]
    split <;> rfl
theorem seven : (List.range 16384).map (cuts 7) = subsets (testList 7) :=
  enumeration (testList 7)
end CutBits
end
section
-- Motions
open Embeddings Batches Diagonals Sieve CutBits
namespace Motions
abbrev Move := Nat × Nat × Nat × Nat
def moves : List Move :=
  [(106181136,106181136,62129658859368976,62129658859368976),
   (6636321,88285446,52220566866812071,14304418821862996),
   (17191986,70389861,37508812091406691,33272515745483416),
   (34628931,52495956,18309787995571501,2948218110165451),
   (52495956,34628931,2948218110165451,18309787995571501),
   (70389861,17191986,33272515745483416,37508812091406691),
   (88285446,6636321,14304418821862996,52220566866812071),
   (19088736,19088736,34353230726575771,34353230726575771),
   (36984321,36984321,15333379999584856,15333379999584856),
   (54878226,54878226,59168463916153876,59168463916153876),
   (72745251,72745251,53147245040077216,53147245040077216),
   (90182196,90182196,38767461459510631,38767461459510631),
   (100737861,100737861,19569775731343651,19569775731343651),
   (1193046,1193046,354421617425101,354421617425101)]
def digit (n i : Nat) := n / 16^i % 16
def vertex (u : Move) := digit u.1
def back (u : Move) := digit u.2.1
def slot (u : Move) := digit u.2.2.1
def undo (u : Move) := digit u.2.2.2
def labels := tags (testList 7)
def act (u : Move) (d : Tag) : Tag := (Relabel.mark (vertex u) d.1,slot u d.2)
def turn (u : Move) (k : Nat) :=
  mask ((labels.filter (fun d => k.testBit d.2)).map (fun d => slot u d.2))
def approved (u : Move) :=
  (List.range 7).all (fun i =>
    decide (vertex u i<7 ∧ back u i<7 ∧ vertex u (back u i)=i ∧ back u (vertex u i)=i)) &&
  decide (((cycle 7).map (Relabel.mark (vertex u))).Perm (cycle 7)) &&
  decide ((labels.map (act u)).Perm labels) &&
  labels.all (fun d => decide (undo u (slot u d.2)=d.2))
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem verified : moves.all approved := by decide +kernel
theorem bit (u : Move) (v : approved u) (k : Nat) (d : Tag) (m : d ∈ labels) :
    (turn u k).testBit (slot u d.2) = k.testBit d.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [turn,member,List.mem_map]
  simp only [approved,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  constructor
  · rintro ⟨a,e,h⟩
    obtain ⟨i,t⟩ := List.mem_filter.mp e
    have y := congrArg (undo u) h
    rw [v.2 _ i,v.2 _ m] at y
    rw [←y];exact t
  · exact fun t => ⟨d,List.mem_filter.mpr ⟨m,t⟩,rfl⟩
theorem permute (u : Move) (v : approved u) (k : Nat) :
    ((cuts 7 k).map (Relabel.mark (vertex u))).Perm (cuts 7 (turn u k)) := by
  have e := v
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at e
  have h := (e.1.2.filter (fun d => (turn u k).testBit d.2)).map Prod.fst
  rw [List.filter_map] at h
  have t : labels.filter ((fun d : Tag => (turn u k).testBit d.2) ∘ act u) =
      labels.filter (fun d => k.testBit d.2) :=
    List.filter_congr fun d m => bit u v k d m
  rw [t,List.map_map] at h
  rw [cuts,cuts,indexed,indexed,List.map_map]
  exact h
theorem sends (u : Move) (v : approved u) (k : Nat) :
    Relabel.permutes 7 (vertex u) (back u) ∧
    ((cycle 7 ++ cuts 7 k).map (Relabel.mark (vertex u))).Perm
      (cycle 7 ++ cuts 7 (turn u k)) := by
  have a := permute u v k
  simp only [approved,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at v
  rw [List.map_append]
  exact ⟨v.1.1.1,v.1.1.2.append a⟩
end Motions
end
section
-- CarrySeven
open Embeddings Batches Motions Relabel Sieve
namespace CarrySeven
def lookup (f : Nat → Nat) := (List.range 7).map f
theorem read_lookup (f : Nat → Nat) (i : Nat) (h : i<7) :
    toIndex (lookup f) i=f i := by
  simp [lookup,toIndex,List.getElem?_range h]
theorem followed (f g : Nat → Nat) (d : Nat × Nat) :
    mark g (mark f d) = mark (g ∘ f) d := by
  by_cases h : f d.1 ≤ f d.2
  · simp only [mark,Nat.min_eq_left h,Nat.max_eq_right h,Function.comp_apply]
  · have r : f d.2 ≤ f d.1 := by omega
    simp only [mark,Nat.min_eq_right r,Nat.max_eq_left r,Function.comp_apply]
    rw [Nat.min_comm,Nat.max_comm]
def carry (u : Move) (w : Witness) : Witness :=
  (turn u w.1,lookup (toIndex w.2.1 ∘ back u),lookup (vertex u ∘ toIndex w.2.2))
theorem passes (u : Move) (v : approved u) (w : Witness) (t : Graph)
    (q : Relabel.check 7 (cuts 7 w.1) t w.2.1 w.2.2) :
    Relabel.check 7 (cuts 7 (carry u w).1) t (carry u w).2.1 (carry u w).2.2 := by
  let f := toIndex w.2.1
  let g := toIndex w.2.2
  obtain ⟨r,a⟩ := sends u v w.1
  simp only [Relabel.check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at q ⊢
  simp only [carry]
  have p : permutes 7 f g := q.1
  constructor
  · intro i hi
    have b := p _ (r _ hi).2.1
    have d := r _ (p _ hi).2.1
    rw [read_lookup _ i hi,read_lookup _ i hi]
    change f (back u i)<7 ∧ vertex u (g i)<7 ∧ _ ∧ _
    refine ⟨b.1,d.1,?_,?_⟩
    · change toIndex (lookup (f ∘ back u)) (vertex u (g i))=i
      rw [read_lookup _ _ d.1,Function.comp_apply,d.2.2.2,(p _ hi).2.2.1]
    · change toIndex (lookup (vertex u ∘ g)) (f (back u i))=i
      rw [read_lookup _ _ b.1,Function.comp_apply,b.2.2.2,(r _ hi).2.2.1]
  · apply List.Perm.trans (a.symm.map _)
    rw [List.map_map]
    have eq : (cycle 7 ++ cuts 7 w.1).map
        (mark (toIndex (lookup (f ∘ back u))) ∘ mark (vertex u)) =
        (cycle 7 ++ cuts 7 w.1).map (mark f) := by
      apply List.map_congr_left
      intro d m
      have h := cycle_within 7 (by decide) _ (Batches.admissible _ w.1) d m
      have e (i : Nat) (l : i<7) :
          toIndex (lookup (f ∘ back u)) (vertex u i)=f i := by
        rw [read_lookup _ _ (r _ l).1,Function.comp_apply,(r _ l).2.2.2]
      rw [Function.comp_apply,followed]
      simp only [Function.comp_apply,mark,e _ h.1,e _ h.2]
    rw [eq]
    exact q.2
theorem preserves (u : Move) (v : approved u) (w : Witness) (t : Graph) (z : Int)
    (q : test 7 t z w) : test 7 t z (carry u w) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at q ⊢
  have e := (permute u v w.1).length_eq
  rw [List.length_map] at e
  have a : (cuts 7 w.1).length≠0 := fun h => q.1.1 (List.eq_nil_of_length_eq_zero h)
  refine ⟨⟨?_,?_⟩,passes u v w t q.2⟩
  · intro h;apply a;rw [e];exact congrArg List.length h
  · change -alt (cuts 7 (turn u w.1))=z
    rw [alt,←e];exact q.1.2
end CarrySeven
end
section
-- SevenPack
open Embeddings Batches Motions CarrySeven Sieve Diagonals
namespace SevenPack
abbrev Entry := Nat × Int × Int × List Nat
def pairs : Graph := (List.range 7).flatMap fun i =>
  ((List.range 7).filter (fun j => decide (i<j))).map (fun j => (i,j))
def graph (e : Entry) := select e.1 pairs
def firstKey (z : Nat) := z % 16384
def extra (z : Nat) := moves.tail.take (z / 16384 % 16)
def witness (z : Nat) : Witness :=
  (firstKey z,lookup (digit (z / 262144)),lookup (digit (z / 262144 / 16^7)))
def group (z : Nat) : List Witness :=
  witness z :: (extra z).map (fun u => carry u (witness z))
def expand (e : Entry) : Row := (graph e,e.2.1,e.2.2.1,e.2.2.2.flatMap group)
def orbit (z : Nat) := firstKey z :: (extra z).map (fun u => turn u (firstKey z))
def codes (e : Entry) := e.2.2.2.flatMap orbit
theorem labels (e : Entry) : keys (expand e) = codes e := by
  simp only [keys,expand,codes,List.map_flatMap,group,List.map_cons,List.map_map]
  rfl
def amount (l : List Nat) := (l.map fun z => (extra z).length+1).sum
theorem length (l : List Nat) : (l.flatMap group).length=amount l := by
  simp only [List.length_flatMap,group,List.length_cons,List.length_map,amount]
def inspect (B : List (List (Fin 2))) (e : Entry) :=
  match e.2.2.2 with
  | [] => false
  | z::l =>
    let s := cuts 7 (firstKey z)
    let r := -alt s
    decide (e.2.1=(amount (z::l):Int)*r ∧ e.2.2.1=e.2.1*((B.length:Int)-compatible B s)) &&
      (z::l).all (fun w => test 7 (graph e) r (witness w))
theorem valid_group (t : Graph) (r : Int) (l : List Nat)
    (h : l.all (fun w => test 7 t r (witness w))) :
    (l.flatMap group).all (test 7 t r) := by
  apply List.all_eq_true.mpr
  intro v i
  obtain ⟨z,j,m⟩ := List.mem_flatMap.mp i
  have b := List.all_eq_true.mp h z j
  rcases List.mem_cons.mp m with rfl|k
  · exact b
  obtain ⟨u,a,rfl⟩ := List.mem_map.mp k
  have c : u ∈ moves := List.mem_of_mem_tail (List.mem_of_mem_take a)
  exact preserves _ (List.all_eq_true.mp verified _ c) _ _ _ b
theorem certified (B : List (List (Fin 2))) (e : Entry) (h : inspect B e) :
    check 7 B (expand e) := by
  rcases e with ⟨t,a,b,_|⟨z,l⟩⟩
  · contradiction
  let u : Entry := (t,a,b,z::l)
  let r := -alt (cuts 7 (firstKey z))
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at h
  have c := valid_group (graph u) r (z::l) h.2
  change (decide (a=(((z::l).flatMap group).length:Int)*r ∧
    b=a*((B.length:Int)-compatible B (cuts 7 (firstKey z)))) &&
    ((z::l).flatMap group).all (test 7 (graph u) r)) = true
  rw [c,length]
  simp only [Bool.and_true,decide_eq_true_eq]
  exact h.1
def bitsOf (l : List Entry) := mask (l.flatMap codes)
def batchMask : List (List Entry) → Nat
  | [] => 0
  | h::t => bitsOf h ||| batchMask t
theorem join_mask (a b : List Nat) : mask (a++b) = mask a ||| mask b := by
  induction a with
  | nil => simp [mask]
  | cons i a ih => rw [List.cons_append,mask,mask,ih,Nat.or_assoc]
theorem collected (l : List (List Entry)) : bitsOf l.flatten = batchMask l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatten_cons,batchMask,←ih]
    unfold bitsOf
    rw [List.flatMap_append,join_mask]
theorem expanded (l : List Entry) : (l.map expand).flatMap keys = l.flatMap codes := by
  simp only [List.flatMap_map,labels]
theorem all_pass (B : List (List (Fin 2))) (l : List Entry) (s : l.all (inspect B)) :
    (l.map expand).all (check 7 B) := by
  rw [List.all_eq_true] at *
  intro r m
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
  exact certified B e (s _ h)
end SevenPack
end
section
-- SevenData
open Batches SevenPack Embeddings Diagonals Sieve
namespace SevenData
def words2 : List (List (Fin 2)) := [[0,0,0,0,1,1,1],[0,0,0,1,1,1,0],[0,0,1,0,0,1,1],[0,0,1,1,0,0,1],[0,0,1,1,1,0,0],[0,1,0,0,1,1,0],[0,1,0,1,1,1,1],[0,1,1,0,0,1,0],[0,1,1,1,0,0,0],[0,1,1,1,1,0,1],[1,0,0,0,0,1,1],[1,0,0,1,0,0,1],[1,0,0,1,1,0,0],[1,0,1,0,1,1,1],[1,0,1,1,1,1,0],[1,1,0,0,0,0,1],[1,1,0,0,1,0,0],[1,1,0,1,0,1,1],[1,1,1,0,0,0,0],[1,1,1,0,1,0,1],[1,1,1,1,0,1,0]]
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def block0 : List Entry := [(2097151,-1,-21,[7471833223512497078271]),(2027007,35,735,[6066169694865271658494,7251066769228167224815,6070763366517401935357,7324835731127515852255]),(1994975,7,133,[3718195514180515237318]),(1994239,-70,-1470,[3714209824919695609790,6066169694865271658366,6135343929611522627518,4894783431303021943741,6070763366517401820541,6209112891556169620925,4968552393202370456507]),(1993055,23,483,[2588422502861261344156,3695227147284841074090,2610597110563133820582,6056948574625021826662,4967471524893822036377]),(1985791,-28,-588,[6212625694869552467385,7393199317681128820167,4810655472834434142150]),(1977855,182,3822,[6213706563178100788667,6209112891556169731517,3714209824919695609278,7394009965888866307543,7172649248024705846750,7389416294266935135719,7168055576402774674926,7467508712322948878007,4811466121042171744214,4806872449420240572390,4894783431303021941693,7324834675596349248471,4899106891068466222055,7329158131496322963063,7466680120342955272667]),(1922303,-231,-4851,[6346026902923722835422,6360096077793219790526,6364166206004707298493,7470970854550448999655,5188186270790327422365,3994102920490336341406,5188203159289936694699,2818122985789339159982,2745215324986590580156,5119027864890357272021,5978533164534205615580,5978515220502427160042,7401812452515949530791,7167430701405795208878,6225832509570628406965,3921735696023738748598,5977941002788204138214,5174693415388371325853,7392625108728505276007,4004404904964158237083])]
private theorem pass0 : block0.all (inspect words2) := by decide +kernel
private theorem bits0 : bitsOf block0 = 0x80000000000000000000000000000000000000000000000000000000000000000000008000000000200000000000000020a000c8002000003200000000000000000008002000000000000000000000002a000c083020000002000000000000000000000000000000000000000000000020002aa80020000002000000000000000000088820a000c02a000c003000000000000008002000000200000000000000000000a00020002020202aa8002000000020002800200000022000000000000000000a0022002aa80200020002000000020002080220000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000004c00040050400000040000000000000000000000000000000000000000000000e880484830c000005a0000000000000000000000000000000000000000000000080004007e0000000000000000000000000000000000000000000000000000000000080020000000000000000000000008000c00e88044400c000000540000000a08040832c80000060000000000000000000888208000802a000000200000002288088820a000002a00000000000000000000000a0008000000000000000000020000002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c000404c0004005000000000000000004000000400000000000000008000c800a00040e88048483020000000c80000006000005a4800000000000008000c08e88044880a000400320000000c08000054a800000600000000000000000008882020008022000800200000002aa8000820a000002a000000000000000000000800880048080804087ee8000000000000000000000000000000000000000000080020000000a8088820a0000000000000000000000000000000000000000000080a080888020000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000400000004000000040000000440000004000000000000000000000040c0000048000000400000004848000040c000004c00000000000000000000000c0000000000000000000000040000004c00000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000c080000040000004c00000000000000000000000000000000000000000000000080000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c000000040700044001000000000000040000000001000000000000000000000a000000000202070e000000000002000600000000010200000000000002000e880302050a022000e0010000000302054a800000000120000000000000000002020000000000000200000000000002020a0000000000000000000000000000000a00020006020207ee81020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000002220002020a002002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000440050400040440000001000000050400440000000001400000000000000000040c000000000700000000000000030c040c000000000700000000000000000000c007000400000000000000000007e004c00100000000000000000000000000000000000000000000000000000002000000000000000000000000000000000004cc830c040c07e00040070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400040404004401040000000000000000000000000000000000000000000400000000000e040c000000000000000000000000000000000000000000000448850a040c07e004c0070000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000400000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size0 : (block0.flatMap codes).length = 577 := by decide +kernel
def block1 : List Entry := [(1908219,-42,-840,[3921735696023738863062,2745755761322741681638,6360704063777207063229,7467508712322948764391]),(1889535,-35,-735,[6134804548806538003962,6135344985142689105654,7245341567877610949807,4884177448960039948181]),(1875967,-133,-2793,[7315648387853454626239,6135344985142689222135,6135294319629705629182,4954771377792995135415,6134720101915482607606,7389417349798101734335,7389383572799826908143,6209113947087336330231,6209080170089061389309,7380160341500192986863,7388809363299728726959,7393132818943011040159]),(1875455,56,1176,[6135344985142689222134,7467508712322948879039,7458285481019304268527,7389417349798101734319]),(1875451,-7,-140,[7389417349798101619375]),(1856767,140,2940,[6134804548806538118522,6143450404577035634106,6135344985142689220214,6152637756578604730038,4884177448960040061845,3708197514228843891606,2601392869805264161702,6064767945066034711669,7380194118498467925163,2745215324986590580028])]
private theorem pass1 : block1.all (inspect words2) := by decide +kernel
private theorem bits1 : bitsOf block1 = 0x40000004001000000000000448106000001600000000000000000000000020000000004c000000000000004c00000000004c0000000000000000000000000040c00200000000000000000040c040c00000000000000000000000002000000000200000020000000000000080000000002000000200000000000000000000004000000040004000000002280000000000000000000000000000002020000000000000808000000000000000020200000000000a0208000000000200200008008000000000000000000000000022000a002800000000000000000000000000000020000002000000000000000220000000000000000000000000000004000000000004000400000000000000000020a00000000000000000000000004c0020a000404c004c001000000000000400002000400400000010000000000000000800040000000000000000000000000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000400044000000000020a0004400200040110000001000000020a080000020004080008800100000000020024000000000100800000000000000000000000004000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004480000000000000000200000000448044800000000000000000000000000004c002000000000000400000000004c004c48101000000400000010000000000040c000000040200000000000000040c044c8004000001100000010000000200080000000002000000200000000008000888010000000100000000000000000080000080004040080004480000440000000000000000000000000000000000000000000000000000000400000000000000000000000000008000000000000000000000000040000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000008000000000000000000000000000000000c000000000000000000004c0000008000004004000000100000000400000010080000000000000000000000000000000004000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000e880000000000000000000000000000000000400000000000000000000000000000800000000000000000000000800080008000000080000e88000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001060000000000800000000001060000010600000000000000000000000202000000000000080800000000000000010100000000000501040000000000000000040c00040080000000000000040c0004050e00000050004000000000000000000000000200000020000000000000010000000000000000000000000000020200000001010008080000050104000000000000000000000000000000000002020200000000000a0a0800000000000000000000000000000000000000000000000000000100000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020a0000008000c000000000020a0000c30e00000030000000000000020a08000000000408000c00010000000002010080000000002400000000000000800000080000400000000000000000080000008e00000000600000000000000000000000000000000000000000000000000e88000000000000000000000000020a08000002010008000c800004000000000004800000000120000000000000020a0808000000000a00080000000000000000000000000000000000000000000020002000200e880020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000080000c0030000000000000000000000000000000000000000000000000000000000008002000000000000000000000004000000000000040c000400040000080000008002000000000000000000000140000000000000000200020002000000020e8800000000000200000000000000000000000000000000000000000000000000048006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000400000004000000000000000400000000000000000000000000000040004000400000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size1 : (block1.flatMap codes).length = 413 := by decide +kernel
def block2 : List Entry := [(1855743,-42,-882,[6134804548806538118458,6135344985142689105462,3708197514228843776902,4953335846615686269844]),(1855583,-28,-532,[7106955099812532797834,5930992045381920440770]),(1852535,-7,-147,[6212625694869552464280]),(1843199,56,1176,[4954771377792995249079,6135344985142689222007,6135294319629705629054,6134720101915482607478]),(1842687,-14,-294,[6135344985142689222006]),(1842683,28,532,[3921735696023738862934,2745755761322741681510]),(1842015,-42,-882,[3709616152784381625238,6144497495888311715226,6153144411553729709718,4885596087515577682325,2745705095809757973564]),(1841659,-28,-504,[3921735696023738860886,2745705095809757973606,3921110812796532133204]),(1841503,14,294,[3939568899432051589782]),(1841499,-14,-252,[7328550145512335573638,6153144411553729708692]),(1840477,-21,-315,[6359589422852186522274,7324024027388611757126]),(1840383,-84,-1764,[7329158131496323072663,6153178188551001948851,6152637756578604729014,7324834675596349359191,7237230866679248405614,7236690434450159782958])]
private theorem pass2 : block2.all (inspect words2) := by decide +kernel
private theorem bits2 : bitsOf block2 = 0x400100040010004001000000000000000000000000000000000000000000000000000000000004c00000000000000000000000000000000000000000000000000000040c000000000000000000000000000000000000000000000000000004000000000100000010000000000000000000000000000000000000040000002000000000000000000000000000000000000000000000000400000000000000000000000000000000106000000000000000000004000000000000000000000000000000000160000000000000000000020000000000000000000000000000000000200000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800004000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000001000000000060000000000040804400000010400000000000000040000014401000000000000000000000000000000000000000000000000000044c0000000000000000000000000000000000000000000000000000020000000002000000000000000000000004000000000000000000000000000400040000000000000000000000000000000000000000000000000000000000000004000000000000040400100000000000000000000000000000000000000000000400000044000000000100000000006000000000000000000000000000400044400000104000001400100000000000000000000000000000000000000400080000000000040000000400000000000000000000000000000000000000400000000000000000000200000000000000000000000000000000000000000400000000000002000000000000000000000000000000000020000002000000000200000000000000020000000200020000000004000000000000000000000000000000000000000004000000000000000000004c0028000004000004000000000000000404000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000004001208400400000000010000000000000000000004000000000000000000000004000400040000000000000000000000040000044c000004401248404400000000000800040008000401160000000000000000040000000000000000000000000000080004000000000100000000000000000000000000000000000000000000000002000800000000020000000000000000100000000000000000000000100000001000000000000000000000000000000020000000000800000000000000000000000010000001140010000000000000000000000000000000000000000000000010005000000100000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000000000100020000000000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000010000000000000000000000000280020a0001008800c000010000000000000003000000000060800000000000000000880000008000000000000000080000000e00048010000000000000000000000000000200000020000000000000012080020009002000b00000000000000200000000000008000000000000020a00016003000000112000000000000000020200020102000a07ac80060001000201220000000100068011600100000000000000000160800000000020001000002022a0028019e02000100010000000000020000002000000000000000000000002202000000200000020000000000000000000000000000000000000000000040000000000000000000040010000000000000000000000000000000100000000000000010000000100000001000000000000000000000008000000000000040c00044005000000114000000000000000000000000002000001228002000100010104000000010107051160010000000000000000000000080000400100040000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000008002001160000000000000000000000000000000000000000000000000000000200000020000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040010004000000408107000000000000000000000004000040010000000000000000004000000000004000000000400000048000404000000010000000000040000200000000008000000000000404004009000400100040010000000000000000000000000000000004000040000000000000000000000000000000000000000000000000048000400d000400000000000000000000000000000000000000000000000040000000001000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size2 : (block2.flatMap codes).length = 378 := by decide +kernel
def block3 : List Entry := [(1840351,42,840,[6153178188551001948850,5977941002788204135138,7393976188891594179655]),(1838591,70,1470,[7467508712322948874935,7394009965888866305367,6066169694865271768438,7168055576402774674542,6065544811638065155444]),(1818623,-49,-1029,[7471563007533848303615,7466969335881718259199,7383979252972045574127,6203405630160469336061,7462645880238435839487,7388876917569013002175]),(1748479,315,6615,[7402623100449949697503,6226643157504628459003,6079089400676087973374,7471798390984058554047,6364993742438316738295,6004455958754127464190,7328618755055092452543,7457137063079965576431,7324025082919778471327,7250526336999078710703,6069952714187502472693,6129619779701113572858,6056121033780413812220,7383369155686020632239,1577237380788961365742,6202778640252673150709,6129585998323041652470,4972065204760077356951,5169741918428229226397,4898566458839377481639,5095973995572402016213,1568016247409320234986,7393200373212295418783,7383402932957029963375,7246135327071412525487,7315310617348829981087])]
private theorem pass3 : block3.all (inspect words2) := by decide +kernel
private theorem bits3 : bitsOf block3 = 0x488060800000680000000000000068800000000000000000000000000000208080000000006080001248102000008000120010400000004801040000000028008000800014280000060012000000800010200408001414000000000000000000022000202080020028000000000000000000008000400800040000000000288080008000140080001040044000000000066012480000142800000000000000000200000020000008000000800000020828000000000008800400000000000000002000080000000020000800000000282080088000400000000000000000000000000000000000000000000000000000000000000000000000000000000048000000800004400000000014000000800000480208000012000000000000008000004810404080120000006000000000000000000000000000000000000000000004000600480000000000000000000000400000000040000000000000000000000800200000000000000000000000000080008000001400000000000000008000004000000000100000000000000010404080000000006000000000000000020800000000800000001040800040100000800000000000800040100000000002000000000080000000000000000000200000008000001000000000000000000000000000000000000000000000000000000000000000000000000000000000488000008000040880000048022000000000000014280004124800040000000080000000100040000000000000000000120000006000000000000000000000008000000000000000100040000000000010200000000000006000000000000000022000000000800000008000000000000000100080004000800040000000000000000440060048000060408000000000000000040000000000000000000000000028080020000000000080008000000000000000000000000000000000000000020800800000800020000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000800000000480004088000000000000000000000004800040000040000000000800000000000000080000000000000000000000004000000000000000000000000000000400000008000000000000000000000000800040080000004000000000000000080004000000000000000000000000000040800000000000040000000800000000000000000000000000000040000000008800400800000008000400000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060808000000010208000020800600000000014280000001006600000001000000000100000000000004000000000000010406000001000004080040000000000800000000000000004000000400000000408000000000000480000000000000000200000000000000000800000000000008080000000000000000004000000000000120010406000004800004080000000000000001000000000000000000000000000000000000000000000000000000000000000000010000001040010000002200000008080000800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000008002000000200000000208088000000000280000000000000010400000001000200000020800200010000080000000000080000802000000000600000000008000000000000000000000008000000800800000000000000000200080000020001000000800000000008000000000800000000000000000000012480000000080000000000080000000001200200000000000200012000000000000120000002000004800000080000000002100000010000084000000400000280080008000000000000000000000000020001000800000000000000000000000002000000000000000000000000000000000000000208000000000000000000000040810200000002808802080000000000004001000000000000000000000006040000000000000008000000000000000000000000010000000000000000014280000000000000000800080000000001400000000000000400000000000002080800000000000800000000000000000404000000010000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000008000000800000000000000000000000000000400000004000000004080040000200000800008000000000000000000000000000000000800000000480000008000000000000000000000000040000000800008000000000000000000000004001000000000000000000000001400000000408000004800000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size3 : (block3.flatMap codes).length = 476 := by decide +kernel
def block4 : List Entry := [(1722495,14,294,[6350367247080711209418]),(1716447,28,532,[4893888332082066965410,7402623100449949582435,7462864375204136192165]),(1715711,-210,-4410,[6079089400676087973246,6226643157504628573627,7402623100449949697495,7471798390984058554039,6004455958754127464174,4972065204760077355927,4898566458839377595303,4893972778973122481077,3713669388583544507318,6152638812109771328631,3718482619172156296510,6069952714187502472565,6129619779701113572730,6056121033780413812092,6129585998323041652342]),(1714527,49,1029,[6226643157504628457881,6153144411553729823130,7402623100449949696451,1568016247409320231874,4898566458839377480069]),(1714415,63,1134,[6364993742438316737173,7471798390984058552995,7462577270695679181478,3939029522990820967510,2758675467133557769318,1637730930538169601066])]
private theorem pass4 : block4.all (inspect words2) := by decide +kernel
private theorem bits4 : bitsOf block4 = 0x100040000012481000000000000000000000000000000000000000000000000000142801000400100000000000000000000000000000000000000000001000000000800000080000000000000000000000000000000000000014400000000600120040010204001000000000000000000000000000104000000000000200000000000000000800000000000000000000001400000000000000000000020000000000800000000000000000000002200000200000002000000000000000200000000002000000020000000000000000000000000000000000000000000000040000004001000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000000000000000000000000040000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000600010080000408000000000600000000010408001040010000000000000000040000000000000000000000000000080010000000000010000000000000000000000000000000000000000000000000002280000000000000000000000000000000400000004000000000000000000140000010400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000600000006000000000001000000040000010400001000000000000000004000000000000000000004000000000000008000000080000000000000000000000000000000040000000001000080000000000000000000400120000000000000000400000000000000001000008000000000004000000000102000000000000000000020000000200000220000000020002000000020000000000000000000000000400000000000000000000040000000000000000000000000000000000481008400000000000280000000000000028000004000000000100000000000400000000000000000000000000000000000080000400000000010000000000080028000000000000000000000040000000000004480000000012000000000004000000000000000000000000000008000000000000000000000104000000000800280000004080000400000400000000040002000000040000124800000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000000002080000000000000000000000000000000000100000000000100000000000140000000001100400000000000000000000000020000002080020000000100000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000080000000000000040000000001000000002000000000000000000100000000000000000400000000020000000000020000000000000000000000000000000000000000000100000000000000000000000120000000000000000000040000000000000000100002000000000001000000102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001008104000800240000020000000000028000000001008800104001000000000000006000880060000000000000000080080000000040800000001000000000028002000000000000000000000000080000000001060000004000000000000001200000020000048000000800000124800800000001020000104001000000000000000000010000000000010104000000012000000000012124800000000000020000880010008000000010004002000010000021060010000000000000000000000000000200000020000000000000000200000000000000000000000000000000400100000000000000000000000000000000000000040000000000000000000000020000000000800000000100040000000000000000000040000000000000000000000000028008000800000142800000000000040000004001000000000600000000010008000020000102000800010001000000002044800000000000000000000000000680080008000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020002146800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000400000000000000000000000000004000000000000000000000000000000000400000800000088000040000000000000004001000000004000000000000000000000880000408000000010000004000000400040000010000000000000000000000000000400000040010000000000004481060000016000000000000000000000000000004000000040004000000000000000000000000000000000000000000000000000000000048002000000000000000000000000000000000000000000000000004080000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size4 : (block4.flatMap codes).length = 364 := by decide +kernel
def block5 : List Entry := [(1710331,84,1680,[7180435901699448586908,6004489735768445502150,2684889615707834368902,3866070152997969020186,6360670286779935049877,3639809642210949286548]),(1707263,-28,-588,[6004489735768445502186,7388875862037846508871]),(1707262,28,448,[6004489735768445502122,7388875862037846508870]),(1687551,189,3969,[7466969335881718255103,7393200373212295417791,6212626750400719179767,5991269199147222388734,7471563007533848417279,7470986687518832695039,7402387716999739561855,7402656877447221827519,7324025082919778474943,7176453382125637557231,5995879759314061319165,7328618755055092456831,7329158131496322964927,7250526336999078718399,7176740486603895581663]),(1682943,28,588,[7466969335881718138111,7393200373212295301023,5986945743503939964668,7324025082919778359711])]
private theorem pass5 : block5.all (inspect words2) := by decide +kernel
private theorem bits5 : bitsOf block5 = 0x44810604080160048006000000016684880608000006800000000000000002068002080100048808000004000004800800000000000800000000000000002006080488080002800100004000000408080008000000000000000000000002000800000000000000000000000000080000000000000040000000400000000022860004800800040808000800000002880100004000000004000000000000020808000000000008000000000000000000000000000000000000000000000002800800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004800288000084800000002000000208000008000000000000000000000006880800080000000800000000000000000000000000000000000000000000000080000008000000000000000000000008000000000000010000000000000000002000000000080000000000000000000000000000000000000000000000000006080800000000000800000000000000080000000000000000000000000000000800000000000000000000010000000000000000000000004000000000100000000000000000000000000000000000000000080000000000200000000000000000000000000000000000000000000000000000002000000000000020000000000044848802800000020800000800000004880000002000000002000000000000068008000800000000000000000000000800000000000000000000000000000006080800000000000800000000000000080000000000000000000000000000000800000000000000000000000000000000000000000000004000000040110000008800000800000008000000000000000000000000000000000000000000000000200000000008000000000000000000400000000000000000000000200000000002000000000000000008000000000040000000000000002000000000000000000000000000000000000000000000000000000000000002000000200000000004800000080000000000000000000000000000000000000000000000400000000800000000000000000000000000000000000000000000000000000040010000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004010200000000440000000000004000000000000000000000000000040000000000000000000000000000000000000000000000000000000001160008000000000004004800024400000000000000000000000004000000000000040000000000000604080000000000000000000000000000000000000000000000000000000000000000000000000000000010602800608000000880800000000000608002000000000000080000000000002080800000000000800000000000000000000000000000000000000000000000488000008000000080000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000010000000002080800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000004000000000000080000000000000000000080000010000000000000000200000000000000000000000000000000000000000000000000000002000000000000020000000000288080008000000080000000000000008000000000000000000000000000000080000000000000000000000200000020000000000000000000000000000000008000000000000000000000000000000000000000000000100000010000000000000000000010000000000000000000000000010200100000010010000000000080000000000000000000000000000000000000000000000400000020010000000000010000000000000401160000002000000000001020200000042000a000000000000000000006000000000000120000100004001006000000020002000000000000000000000000000000000000000000000800a00000020000000000000040800000000000008000000000000000000000000000001400000000000000001000000000000000000000000000000000000000000000000000001000000000800000000000000000000000000000000000000000000014000001000100000000000000000000000000011000100000000400040000404001000220102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400000000000000000000000000000000000000000000000000000000400100000000000000000000000000000000000000000000000000020000002080020000000000000000000000000000000000000000800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000040000000000000000000100c00104000000000000000000000000000000000040000100000001000c0000000000400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000004000000004000000400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size5 : (block5.flatMap codes).length = 357 := by decide +kernel
def block6 : List Entry := [(1682942,-21,-441,[7393200373212295301022,5986945743503939964604,7324025082919778359709]),(1655935,14,294,[6069951658656335872440]),(1648127,133,2793,[5179591079986282578839,5105822105720448041907,2745215324986590577590,6360164687335976551543,6355790566179710534782,7471798390984058553559,5189013807223936746907,7402623100449949582999,4003611145255086410135,2823307754910806804903,3995183784675778972734,5991235417769150353012]),(1647967,42,798,[7470986687518832804011,7394009965888866304647,6066168639334105170612]),(1647855,84,1680,[7452847384452004003997,7471798390984058552519,7401811396984723947915,7235795343748268769678,6152062492094755717586,6055222772376898847202]),(1643775,-112,-2352,[6360670286779935047867,7467474935325676749015,1646412675188540785358,1577271157803279401692,5175267624343000269703,5180366895665581344027,7329158131496323074199,1564517157194087221972])]
private theorem pass6 : block6.all (inspect words2) := by decide +kernel
private theorem bits6 : bitsOf block6 = 0x1000000000001000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000001100000010100110000000000000000000000000000000000000000000000000001400000104011000000000000000000000000000000000114400000000000000040000104001000000000000000000000000000000000014140000000000001400000000040010000000000000000000000000000000000002000000000000000000000000000200000000000000000000000000000000000000000000000000040000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000010000000000000000000000000000000000000000000200000000004182000011000100000000000000000000080000000002000000000000000400000000000000000000000000000000001100000000000044010400001000000001000040000000040000000000000000000000000000000011000000080000004080000001000000000000000202000020020000000000002200000020000000000000002000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000004000000000000000000000002000000000000000000000000000000000000004000000000000000200000000000000000000000000000000001100000010100000011200000000000001000000001000000000000000000000000000000000000000000000000000060012000601020000000000000000000000800200000000004100000200000004001600001110010400000000000000200000000008000000401000020000000011100004010600140000000002200000200000002000000000000000000000002200000020200008000000000000000000040000000000000004000000000000000000000000001000000000000000000008000000000202000c00000000020000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000030248000000000001004c00000000000000000000000000000000000000000400400000000000000000000000040000000000000002000000120000000000400300480000500000000000000000000001004c0000100000000000000000000400000000000000000000400000060004000040c0010000001000000000000000000200000000000000000800000200000000088000000000280000000000000000000000000000000000000000000000000000000000010400000000000000000000001000000000001000000000000000000000000002080000000000000000000000000000100000000000000002000000000000000000000000000000000000000000000000000010001000000000000000002000480000100000000000000000000000000000000000000000001200000006001200000102000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000002000400400020000000005040010001401120000000000000000000000000000000000000002000000000000000208080000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000040000000000200000000000008000000000000000000000000000a000000000600030000000000000000020000000000000000000003020000208003000100000030000000000000000000080000000000000000000000000000000000000000000000000012000000030200480000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000008000000000c208000040000000030000c00000000000002000000000000000000002000000a00000000000008002800000000000000000000000000000000000000000000000000000000000014011001040000000000000010000010000000000000000010000000000000000003020000000000000000000000000000000000000002000000000000000000280032000e00000000110000000000000000000000000011000100000000004080000040c00000000000000000000000000000000001020000000000000000000000000000000000000000001000100000000000005000000000000000000000000000000000000000000000000100003c009000840000000000000000000000000000000000000000020200002000000a0000008020800000000000000000000000000000000000000004000000000000000040000004000400000000000000100000011400000000000810000000000a00002080008000000000000000000002000020a0000000000000000a00000000000008000800000a000000020000000000000a00000000004800208000000900000000004000418200000000000000000000600000000000000000000000005a00000082008800000000000000000000000000000000000000001010400000120000000040800000000000000000000000000000000000000004010600000100000000004800000000000000000000000000000000000000080820a000800a0008002000000000000000000000000000000000000000 := by decide +kernel
private theorem size6 : (block6.flatMap codes).length = 406 := by decide +kernel
def block7 : List Entry := [(1642367,112,2352,[6365027519435588977083,7471832167981330678231,5189047584221208986939,2827901427046120899902,7402656877447221823031,5179523525716998310791,2749454333753916869556,1568874389849741151188]),(1634559,126,2646,[6143451460108202230714,7180435901699448587726,7255069343621409097278,6212626750400719178169,7393200373212295416263,1347590733543116065692,1421089479463815826346,1490247877134561528774,7107782636277343931549]),(1622015,-70,-1470,[7393200373212295416767,6212626750400719178743,7466969335881718254975,5105822105720448044919,1564050621182056288126]),(1620831,140,2800,[7328568089542108857694,6153144411553729824214,7106937155780754228910,7324025082919778470567,6143451460108202232501,7255120009134392691815,4967471524893822242133,1425700040355430485340,1352201294434730724714,1352167513056658804326])]
private theorem pass7 : block7.all (inspect words2) := by decide +kernel
private theorem bits7 : bitsOf block7 = 0x400100000010000000000400001160000000040800000480060000000000000000000000000000000000000000000000000000000000080120000000000000000000000000000000000000000000000000000810200000000000000000000400000000000000000000000000040000002000000000000000010000000000200000000000000000000000081140000000000000002000000020002000000004000000000004000000200000020000000000000006000000020102000000000400040000002000000000000020000000000000002000000060012000000200080020000000000000000000020000002000800202080020028000000000000000000000000000000000000000000000000000000000000000000000000000000200008000000008000000000000000000004001000000100000000000000000000000080000008000000000000000080000001000000010000000000000000000000000000000000000000000000000014081028000000000000000000000000200000000000008000000000040000000000001200000000040000000000400000000000022000000208002800000002042012484080042008006000000000000000000012000000000000000000000000001020000002000000000000000000000000000000000000000000000000000000200000000000000000000000000400000000000000000000000000040000000000000000000000000004000000002000080000000000000400000000000000000000004001040048000000000000200000000004008000000000000000000000001404080000040000000000400000000000024800000428122040000002022000480080040808006000000000000000000000000000000001160008088000000010000001000000000000000000000000000000000014201008000000000008002800000000000000000000000000000000124000000000100800000000000800000000020800000000000000000008000000000000000020000000000000000000000000000000000000000000480020000000000000000000000000000000000000000000000014000000200080000000000000000000040800000004004804200000124800006000000000000000000000000000000000000000000004001040000004000000000000000000000010080000000000000800000014080800000000000800000000000000000000000000000000000400100800000000000000000000040800000000000000000000102000001400080000000000000000000880000008800000000000000000040006084800000000000800000000080000088000000000000000000000000008002000000000000000000000000000000000000000000000000000000000100000000000000000000000000010000000000000000000000010000000000000080020800000080000100000000000000000000000000000002000000000000000000800001000800000000000000000001400001020000000001000000000000000000000000000002800200000000000480020000000000000000000000000000000000000000001160000002020800004000000000100000000000000000000000000002000001248002000000000002000000000002000000000000000000000000006400000042000000000000000000020000002200000000000000000002000000000000020000000000000000000000000000000000000000000000020000800000000800000000000000000000000000040000004001000000008000000800000000000104000000000001004201040000004204000000000000080000000001240810004001000000001001040060040001000000000000000000010080000000000000000200000001028000020000000000000000000000000000004001006200100124804284000810404001040000004000000000000000000004800000080120000002000000000000080000000002000000000000000000014001420000000000800000000000000000020000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040800000000000000100000000000000000000000000006000000620000000000000004000000000000000000000000000000004001014280100026002484000810204081020000002000000000000000000024800002080020800002080000000000080000000000000000000000000008000040010004080160400100040800000000000000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000000000080020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000040000000000000000000040000004400000000000000000000000004080060040000000000000000000000000004080000000000000000000001240480000000000000000000000000040000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size7 : (block7.flatMap codes).length = 448 := by decide +kernel
def block8 : List Entry := [(1619703,126,2646,[7315378171618114356126,6143451460108202230742,7329158131496323073438,7453692864932550493854,7388876917569013107101,7393200373212295416235,6212626750400719178197,7462645880238435945533,1343554382876375207484]),(1618175,-84,-1764,[7471798390984058552731,6364993742438316851667,6143451460108202230706,5995772086339376989154,6153178188551001949299,7393200373212295416199]),(1617407,-182,-3822,[7393200373212295414687,6212626750400719176691,6065629258529120666614,7466969335881718252671,7470986687518832805087,7452847384452004005103,7394009965888866305439,7401811396984723949215,7324025082919778470303,7250526336999078709679,6069952714187502471669,7328618755055092452415,1559727165538773978748])]
private theorem pass8 : block8.all (inspect words2) := by decide +kernel
private theorem bits8 : bitsOf block8 = 0x100000000000101040000000000000100000000000004000000000000000000000000001000100140000000000000000000000100004000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000001100104140000141040044000000000000000001000000000000040001000001000000000100040001000100000000000000000000000001000040001000000100004000100000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000100000000000000000000080000000002000000000000000000100800000000024000000000000000000000000000000000000000000000000000080000000006000000000000000000000000000000010000000000020002006880020000000000000000000200020090080200000000000000000000000000000400000000010000000000100001040408004000000600000000000000000000080000000002000000000000000000100000000000004000000000000000000008000000000200000000006688040098000000000000000000020000000000820000000000000000000200880000002080000000000000000000000000000000000000000000000000000000000102000000120000022000000000000000001000000000000010004000000000020000000012000000600000000000000000000000001000010004000000000001020000002000000600000000000000000000000000000000001000000000000200000000200000000000000000000000000000000000000000000000000000060000000060000001160000000202000200686800020200024090800200000000020000022000000000000000020020000200200020668804209800002000000220000000020000000000000220000200208280020088200000200000020000000000000000000000000000000000000000000800000000020000000000000002000000000000000100000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000000400000000000000020000000000000000000000020000000000800800000000020000000200000000000000000000000000000000040040000400480040000002400000004000000440000000040000000000000240000000408080020000000000000000000000020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000000000006020800000000000000000000100000000000004000100000020000000000000800020000000000000000000000000000010004001000000001020000000000081200000000000000000000000000000010000000000000000200000000005aa0a00800000000000000000000000000000000000000000000120000000000004801160000000000000000000000000000000000000000000000000000000000000000000000000002000200080008000810085aa0a400000802080000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000020000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000200000000000000000000000000020000000000900000000000000000000200000000000000a00000000000000000000000000000080000000002000000000001000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000000000a4000000000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000101000100000100010100010400000100000000000000010200000000000000000000000000000000010000400000000000000000000000002000000000000100000000000100010000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800080020000000028820a00840800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000800080004000800003cc0000000080000000000000004000000000000100800000000000010000000c000000000000000000000000008000000000000000800000000000800000000c2000000000000000000000000000000000000006880800890004080820000002000000090080000000000004800000000000000004800040040000000040000c008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size8 : (block8.flatMap codes).length = 392 := by decide +kernel
def block9 : List Entry := [(1615359,56,1176,[7393200373212295414175,6212626750400719176179,6208218847866381353970,7453659087934275552463,7315310617348829972879]),(1615199,7,140,[7324025082919778353295]),(1611007,-56,-1176,[7329158131496323072159,7457170840094283612367,7388876917569013105039,6134804548806538117618]),(1608959,-14,-294,[6069952714187502469620]),(1608958,14,266,[6069952714187502469588]),(1601791,-14,-294,[6143451460108202115898,6212626750400719063353]),(1597727,7,133,[4967471524893822124312]),(1591423,-7,-147,[6069952714187502354744]),(1589247,7,147,[6212626750400719063927]),(1588063,-28,-560,[3860666880455142900566,3939568899432051590550,4967471524893822126421]),(1585807,14,210,[4954501157692184412482]),(1585407,14,294,[4972874797436648128915,6143451460108202115890]),(1585395,7,119,[3866070152997968904578]),(1585375,-14,-266,[6143451460108202230322]),(1585374,7,84,[6143451460108202115618]),(1584639,49,1029,[6212626750400719176563,6065629258529120551798,7470986687518832690395,7394009965888866305431,6069952714187502356853]),(1583455,-28,-560,[6364182038973090988185,7470986687518832689347,5180400672662853468547]),(1583343,-56,-1008,[6364993742438316851349,7471798390984058552483,3929842170989251871058,2749454333753916866914])]
private theorem pass9 : block9.all (inspect words2) := by decide +kernel
private theorem bits9 : bitsOf block9 = 0x100000000000000000000000040000000000000000000000000000000001000000000000000000000000000001040000000000000000000000000000001000000000000000000000000000000140000000000000000000000000000001114000000000000000000000000000400000000000000000000000000000000000000000001000101000001001000041440000000000000000000000000000000000000000000001100000000000044003000000000000000000000000000000000000000000000000000001010040403000000400000001000000010000000000000001000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000130a000000000300130000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000040000000000000000000000000000000002000000000000000000000000000001140000000000000000000000000000000000001000000000000000100000000100000000000000400000000000000000000000440010009110000001000000000000000000000000000000000000000000000000000001000000010000000200000000000000000000000000000000000000000000000000000001000000000040000000000000000000000000000000000000000000010000000000000000040000000000000000000000000000000004000000000000000000000000000401100000000000000000000000000001000000000000010001000010001000010000000000000000130000000000000000000000000003001300000000010001001400000000000000000000103000000000000000000000000100301030000101040002000000004040000044001000911000000000000000100000010000000002000000000000000000000000000000000000000000000000000000000202000000002000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000000000000000000000020000000100000800000000000000000000000000000000000000000000000000000000000000500000000100000000020000002020000002000000010000000000000000000000000000010004000000000000020000000000000800000010000000100000000044000000000002020000000082020000000000008600000000000000864600008800110a0000000000000000000000000000000000000000000100000000000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000001000000000000000000000000000000000000000000000000000000800000000001000000000000000000000000100000000000001000000010000040001000400000000000000000000000000000000000000000000000000000000000100000010000000000000000000000000040c00000000000000000001000c0001040c01100000000000000000000010000000000000000000000000000008000000a0000000000000000000000000000000000002000000000000000000000000000000000000000008000008000000000200000000000000000000000000000000000000000000000000000000800000000000000000000000000000000800000000000000000000020008000000000000000000000000000200000200a00000000000000000000000000000000000000000000200000000000000010000000100010000000000000000000800000000020000000000000000000000000000010000001000000000000000000008000800a00000000000000000000100000000000201000000000000000002000000000000120000000000000010120002110aa000000000000000000000000000000000000000000000000000010200020002000200000000000000001000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000102000000010001000000000000000000080000000002000002000000000000000000000001000000100000000000000000000000000000000100800000000000000068000000000000000001000000100000000100000000000000000000000000002000000000000000020000000000000000000000008001002800080020000002020006001200000002000000000000000000000000901200000000000000000002000200000000000000000000000800000000020a00080000000000000000000a0000020a00000000100000080000000010000c0000040000000000000000000000000000000000000000000010000008000000c0000000000000000000000000000000040000130a20000800901c0080010083009400000001000002101c800e010c8370000000040000000000000000000000000000004800000040000004040004001400000100000000000010010000000002101c00000000000000000016000400100000001e00000010010000000000800e810c00000004000600040100000001000000020a000000008028000002088220800000000000000000000000000000000000 := by decide +kernel
private theorem size9 : (block9.flatMap codes).length = 399 := by decide +kernel
def block10 : List Entry := [(1582591,-70,-1470,[6212626750400719176051,7394009965888866304407,6213706563178100900275,5105822105720448041779,2745215324986590577462]),(1582431,-28,-532,[6143451460108202229873,7470986687518832803979]),(1581567,7,147,[6212626750400719061299]),(1581407,21,378,[6143451460108202229809,7453659087934275551369]),(1581343,-7,-105,[6213706563178100785169]),(1581199,7,70,[5189013807223936745473]),(1578239,42,882,[7329158131496323072151,6153178188551001948339,6134804548806538117490]),(1577215,-28,-588,[6153178188551001948211,7467474935325676748947]),(1577055,-14,-224,[7393976188891594178563]),(1576191,7,147,[6069952714187502354804]),(1576190,-7,-105,[6069952714187502354772]),(1575039,7,147,[4008744193831630897171]),(1575027,7,42,[4004420737931657183234]),(1574687,14,224,[7402656877447221821475]),(1574519,14,210,[7471832167981330677781]),(1574143,-14,-294,[7329158131496323072023]),(1521631,168,3528,[2758996348640289834942,6364418477952462441949,7471223126498204143083,5188438542738082451133,4007883935899711655614,5119263248338503028455,3644426552283997884318,2463852945961069531054,2679738611263453892540,6359843805845287704190,3570690312128502798238,2758726132646541482429,6005284550719906208221,3939029522990820862395])]
private theorem pass10 : block10.all (inspect words2) := by decide +kernel
private theorem bits10 : bitsOf block10 = 0x2000000000002000000000001000000000000000000000000000000000000002000200000000000000000001000000000000000000000000000000000002200000200000002000000000001115000000000000002800000208022000000000000000000001000000010001011500000008000000800200000020000000000000800000000020000000000011450000000800200000000008002000000000000800200000000000000000001415000000000000000000000000000010000000000000001000000010000000111500000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000012480080400000002000000000000000000000000000000000000000000000000600080000000000000000000000000000000000000000000000000000000000280000000000000000000000000001000000000816480880020000002800000004000800480000000800000000000000000000000000000000000000000000000800000000000000000000000000000100000800200000000000000000000000080000000000000000000000000000000000000000001000000000000000110000001000000040000000100000001101000000000000000000000000044000000000000000000000000000000001000000000000004000801268008040800000002000000080000020800000000000000000000016280800040008004800000002000000280000000800000000000000000000000080000008000000000000000000000000000000000000000000000500000000006000800600080000000000000000000001000100010001000000010000008000800000280000000000000000000000000000010000000000000101000008002080000008000000000000000000000000000000000000010000001100000000000010000000100000004000000000000000110000001010000011150000000000400000000000004000000000000000400000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000400000000000000000000000080000000000000000000000000000000000000000001300000000000000010000000000000000000000000000000000000000004080000008000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000710000000000000051000000000000005110000055000000551100000000000000000000104000000000000000000000000000000001000000000000004000000000100000000000000000000080000000002000000000000000000016280000200010006000200000000200280000000000200000000000000000000080000000002000000000000000200000000000000000000000000000000000004800000080120000002000000000000001000000010001000000010001000000000000000000000000000000000000000000000000000000000000000000000880200000002000000000000000000000000000000000000000000100050000000000000000000000000000000000000000000000000000000000000011000000400000400010000000400000000400400000000000400000000000000000000000000000000000000000000002400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000020a0000000002000302000000000000000000080000000000000000000040000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000080000000000000000000000080000000c00000000000000000000000000000000000200000000000000000008000000aa1001000000000000000014004000400000000000000000000001000100010001000100000080000000006000000000000000000000000000000000000000000000000000080020000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100170001000100010000000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000002000000000001003d00110005000100000000000000000000000000000000000000000000000000000000000000010000000040000000400000000000000000000000000000000000000000010000000000000000100800000000020a000a0000000000000000000000000002000000000000000000000000000000080000000000000000000000080000000a000000001300020a2b0200080000088a0b0f000000000000010200800000008e0003000000000000000000000000000000000004000000000000005b000000030001000001000000110000000100000001020000000000000000000100000000000100000000000000000008000000800000001f000000110000001f0005001f00010000030200023313000a0100008a7b8b0002000000000101000b000900af111e := by decide +kernel
private theorem size10 : (block10.flatMap codes).length = 462 := by decide +kernel
def block11 : List Entry := [(1451487,-126,-2646,[6209112891556169728441,6135343929611522621882,7389416294266935132615,7458252759554201436619,7180975278107531100622,6351161006500002611674,6004996390709478769130,1578352021731027928010,1647239156074881436106]),(1445887,-49,-1029,[4899106891068466217911,6079410282182819923319,3718533284685139773879,6152317930619082476670,6069327835340092837748]),(1445727,-84,-1596,[7471561952002681815719,7402047835964095283883,7254474024026343424686,6364757303456940114613,2758996348640289834342,3938708641500132232278]),(1445615,-154,-3080,[7177227086741541438109,5996923684030776034019,5987702563742396662502,4894783431303021937571,2681174142440762983334,7181296159583061361758,7402386661468572959847,7402047835964095284331,7462644824707269347495,7462000950677655472301,7392826714905641700395])]
private theorem pass11 : block11.all (inspect words2) := by decide +kernel
private theorem bits11 : bitsOf block11 = 0x140000010401100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040020000400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000200004000000200000000000000000000000000000000400000000000000040000000000200020000000000000000000200000002000002200000000000020208000200280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000010401100000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000042000000400100000000000000000000000000000000000000000000000000000100000010400100000000010000000001000400104001004000000011000000200001400000008000000000000000001000000000000000400000000000000002001000000100000000000200000000020000002000000000000000020000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000100010000000000000000000000000000000000000000000000000000100000010400100000000010000000001200000102000002200000011000000400000000400000000000000000000000000000000000000110000600000000000000000000000000000000000000000000000000100000040000000006001000000004044010080000000000000000010000000000000000400000000600040440010000001008000000002000000000000000000000000000000002200008000000080000000000000000000400000000000000000000000000000000000000000000000000040000000000000200080000000004010004000000000001020408000000000008000000000000000000040000000000000000000000040000004801000000100000000000400000000040000004001000000000000040000008801000000068000000000000000000000000000004000000000000000000020000010000001008000000004000000200000004000000000800000604401000000010000000688000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000280000000008000028800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000004000000040110000000000000000000100000000200000020000000000010104000000040000000000000000000000000000000000000010400120000000000000000000000000000000000000000001000000000001010400000001200000000001212480000000000000000000001000000000000000040000000100012104001000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000001040110000000000200000020000008010400801040000001020000102000060000006000000000000000080104000000000800040000000000000600200000000006000000000000000080004008000400100000000000000000406000040040000000000000000000000001000000000000040000000020000002102000801248006000000000001200100000001200000000608000120000000000000000688000000000000001000102000001000000000048000180004000406000140000000000000000000020002000800200280000000000002000800000000000000000000000000000000000000000000000000000001400140000000000000000000000000000000000000000000000000002000000200000001400000000000404080000000000000000000000000000000200020028000000100004000000800048006000000000001200100000000200000000608040020400104000000400088000000000000000000000001400000012000614280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400008000400040000000000000000000000000000000000000000000200000000000202080000000000000000000000000000000000000000000000000000000000000000400000000000000000014000001000000000000000000080020000000000400000000000000140408102000000200000000000000000000040104000001000000000000000180004800200000120000000000000000000040004000000400400000000000042008806000000000000000000000000000000000000400008000480020000000000000000000000000000000000000000000480020000000204880200000000000000000000000000000000000000000000400060048800600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size11 : (block11.flatMap codes).length = 413 := by decide +kernel
def block12 : List Entry := [(1445375,98,2058,[7181550542641515152093,6005570599696194028267,6004996390709478769390,4899106891068466217895,7389416294266935133543,7466968280350551656631,7172649248024705846366]),(1417215,-217,-4557,[7462916096232184301055,7471223126498204141311,7389417349798101731263,7466648454391029402879,7177228142273710739183,5996924739562945335037,5992350067455770709758,7392862602965306003359,7388268931343374831535,4820944804348565344221,4825268264114009624555,6207678415910027350005,5987182178119616401404,7388302708614384162671,7392625108728505276319,7315648387853454629311,7328261985504739416543,7246473097576037067199]),(1353207,-28,-588,[6350872846489575178716,6133909453965380241848]),(1351679,266,5586,[7389417349798101730239,6209113947087336326135,7462916096232184300927,7471561952002681816511,6364757303456940115447,7471223126498204141279,7458251704022032140015,7315648387853454625215,6135344985142689221111,7392862602965306002335,7388268931343374830511,6207678415910027348981,6133909453965380242422,7466648454391029517439,7315378171618114358591,1565131489490604609150,1643204915762802937579,5100873771229756215157,1559963600154450415484])]
private theorem pass12 : block12.all (inspect words2) := by decide +kernel
private theorem bits12 : bitsOf block12 = 0x143c0000134c0770144000001332070e1428007e12480660000000001200105060000048000040804000000000004000400400000000410000000000102004080000150060004800400000000000000000004000400440100000022010000080c0000800c0000000000000000000c0008400c0008040000000000000100004000000004000000000000015546000480040004080400040000000020a10000000c00000400000c00084020800c00000000000c000800000000000002a1000040000000000c000c00080420080c000c0008000000000000000000002200000000080000000800000000000000080000000000000000000022000000000004c02080880130000002800000000000080000000902000010420100000124812000208a80000480000888000000000000000000000000000000000000006004000000880800600000008000000000080800000802000000000000000002800e00088800000080000000000000000000000000000000000400000000000104010000000000000400000000000000000a00000000000808000000000000010400110000000000014000000000000000000000000000000000000000000002000e0000000000000000000000040008080000000000000000000000000000020008020000000000000200000000000000000000000000000000000200000000000000002000800002000800000000013320000280000102080010020000000120012000200a80000000000000000000000000088000000000000000000000010201020000000000020a0800000000000000000000000008080000000000000100001100000000000000000000200080000000000000000000000000008000006664000000080000000800000008002066000020800000000800000000000002800e000880000000000000000000000080400000000000000004000000000002080e000000000008080000000000000008400000000400000000000000000002000800000000000000000000008000000002000000000000000000020000000004c00480200080000000004a000000000800000a0000000000000000000000012000000010280000000000000000800000000000000080000000000000000004000400400000000000000000000000080800000000000800000000000000000e0008040000000000000400000000000000000000000000000000000000000004080400000000000808000000000000000820000000000000000000000000000e0008000000000000000000000000000000040000000000000000000000000000000000001000000000000001000000000000000100000000600000008000000000000000000000000000000000000000000000000000000080000000000000000000200000020000008000000800000070e28000000000408800800010000001050020010402000000800000080000040008800000000008800800000000000040800000408000000080000888000000000000000000000808000000000000000800000009000008880000000000000c0000000000040000000000000000000125a000040008000000000008000800212482000000200000080000000000000000000000010000000000000000040000012000000000000000048000000000008800000c80000008080000000000000009000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000020802000208a80000080000888000000000a0000000000080800000000000000208010200008000000600008000208000000000000020000000000000800000000800000006000000000000800008000000000000000000800000000800000088800000804000008400000000000000000000000000000000000000000000000000000000000000000000000000000000008000000020008000208000800000000000000000000000000000000000000000000000000000000000000000000080800000000000008000000000000000804000000000000000000000000000000000000000800000080000000000000000800000000000000000000000000000143c0800200000000000800080000000142800100004000000800000000000006000a800200000000000000000000000400400000000000000000800000000000000000000000102000000000000020000000000000000008000008000800000c000000000000000000000000000000084000000400000000000000000000000006800000000000000008100810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000200814000000000000000000000000000000000000000000000000020000000000000800000000000000000000000000000000000000000000008800800a8000000808000000000000000900000000000000000000000000000a800800080000000000000000000000000000800200000000000000000000000808000000000000080000000000000008020008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000812000800000000000000000000000000000000000000000000048002000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size12 : (block12.flatMap codes).length = 609 := by decide +kernel
def block13 : List Entry := [(1349535,-70,-1470,[7389417349798101729693,7315648387853454623134,6209113947087336325603,5119263248338503025603,7323687312672789055883]),(1349367,-126,-2520,[7402386661468572959147,6226406718523251835349,6152637756578604728790,6355195246584644977340,7471223126498204140231,7236942705898746758030,7315378171618114356510,6129579660738019412436,6133909453965380242100]),(1347071,154,3234,[7466968280350551654591,7457677495035316879599,7251066769228167332271,6070763366517401928181,6066169694865271767542,7181550542641515152079,6004996390709478769404,7388268931343374828431,7393199317681128817951,6064734163687962790388,5991229080184128228084])]
private theorem pass13 : block13.all (inspect words2) := by decide +kernel
private theorem bits13 : bitsOf block13 = 0x104000000000000010000000000000400000000000000000000000000000000001400000000000000000000001000040000000000000000000000000000000004400000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000004000000000000000000000000000000000000000000000000000000000000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000020000000000020000000000000000010200000000000602080000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000020000010010000400480000000100000202000100000002000000000000000000000000000000000001040000000000000102000000000006000000000000000000020000000000020208000000000000040000000000040000000000000000000000000010000100000000000100000000000000440004000000000200000000000800000000020080000002000000000800000088000000000000000000000000000000000000000000000000000000010200000012000000000000000000000100000000000000001400000000000002000000001200060000000000000000000000000010000001040000000000000102000000200006000000000000000000000000000000000440000000000000020000000020044000000000000000000000000000000000000000000110000000000000000000000000000001000000001200000100000002000100100004004848011000000240000000000010000000100000010200000020001010000110000000404488042000000000000000020000000200000000088000000000020080800020880000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000040000000000000000000000000000002000000000000000000000000000000100000000000000000000000000000002000000010000000000000000000000040000000100000000000000000000000000000000000000000000000000000000000000001000000110000000200000024000000110000000100000010000000000000000000000040000000020000000000000000000400000004000004400000000000060448800600000000000000000000000200000002000800200880000000000020088000000000000000000000000000000000000000000000000000000000000000000000001020000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040110000000000000010200000012000800000000000000000000000000000040100000000000000000000002000050a00000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000102000800040104040000000040100850a0000000020002000000000008000800a0a000000000000000000000a0a0000000000000000000000000020000000000020208000000000000020000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000200000000000000000000020000000000000000100000008000000200000000000000000000a00000000000000000000002000000000002020800000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000400000000008800a0000000000800080000000000000000a00000000000000000000000a0000000000000000000000000000000000000000000000000000102010200000000000000000000000001000000000000000100000010000100020000000000010200000000000000000000000000000000001000040000000001020102000000000000000000000000000000000000000000000040000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121200000020200012120000008080000000000000000000000000000000000014000600120000000010000400280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000001040c0000020000020000000020000030c000000102000000000000010000000000c0000000000000000000002000000000000000000000000000000000000000000000000000000200000000000000c000000000000000000000001000000040000000020000000000000020000000000000000012000000140008000000000200c00000000000000000000000000000000000120000000000808012000000000000000000000000000000000000000000000000600008006000000000880060000000000000000000000000000000000000002080800000000000800000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size13 : (block13.flatMap codes).length = 350 := by decide +kernel
def block14 : List Entry := [(1331455,42,882,[4968552393202370560339,6144532328416750551603,6135344985142689219126]),(1323487,28,588,[6209113947087336325433,6135344985142689218874]),(1318911,-42,-882,[6209113947087336326007,7471561952002681816503,6135344985142689220983]),(1317727,70,1400,[5102309302407065190755,5188777368242560123285,4008203761859233792406,5119602073842980700579,6226067893018774160067]),(1317371,42,756,[5102309302407065190741,3921735696023738859862,6209113947087336325685]),(1315471,-14,-182,[6226406718523251834913]),(1315071,-7,-147,[6135344985142689103926]),(1315059,-7,-84,[3921735696023738744852]),(1315039,7,133,[6135344985142689103922]),(1315038,-7,-63,[6135344985142689103906]),(1314303,-56,-1176,[7466968280350551654583,6070763366517401928053,6066169694865271767414,7181550542641515152077]),(1313119,14,252,[4008203761859233792022]),(1313007,14,266,[7181550542641515151433])]
private theorem pass14 : block14.all (inspect words2) := by decide +kernel
private theorem bits14 : bitsOf block14 = 0x10001000000010000000014400000000000000000000000000000000000000000000000000000000000004104000000000000000000000000000000000000000000000000000000000000401400000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000000000000000000000000000000010000040200000000000000000000000000000000000000000000000100000000000000420000100000004000000040000000000000004000000000100000010000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000101040000000000000000000000000000000000000000000000000000000000001440000000000000000000000000000000000000000000000000000000000000040100004000000000000000100000004000000001000000044000004400100000540000000000000000000000000000000000010000000000010000000100000000000000000000000000000000000000000000000000000000000000010001001400000000000000000000000000000000000000000000000100000000000101040000000000000000000000000000000000000000000000000000000000001440000000000000000000000000000000010000000100000000000000000000000400000000000000000000000000000000000000000000000000010000000000400000000000000000000000000000000000000000000100000000000000000400000040000000001000000100000004400000100000004040000044001000000000000000000000000000000000000000000000000000000000000000000000000000120000002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000001000000120000000000000800000000000000000000000000000000000000000000000100000000000000000001000021000000001200000100000012000000000000000000000000000000000100000000000001000000000000000000000000000000000000000000000800000000000000000461000046001008001000004600100000010008000000000044000000000000000000000000000000000001000000000001000000000001000000000000000000000000000000000000000000000000000000000001000000110000000000000000000000000000000000000000000000010000000100000110000000000000000000000000000000000000000000000000000000000000100100000000000000000000000000000001000000000001000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000001000000000000000000000001000000001000000000000000000000000000000000000000000000000000000000000000000000000000208080200000000080202080000000000000000000000000000000000000000000000000008000000800000000000000000000000800000000800000000000008020000008000000000080000000000000202080002000802a0000a000000000000000000000000000000000000000100010000000100000000000000000000000000020000000000020208000000000000000000000000000000010000000000000000008000000002000800000000000000000002000800a0000100000000000012080008100802a00000000010000000000000a000000000011a00000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000001000000000001000000000000000000000000000000000000000100010000000100000000000000000000000000020000000000020208000000000000000000000000000000010000000000000000000000010001000000680000000000000080000400100000000000000000000000000000000000000000000000000000001200000001000000000000000000000000000000000000009400060012000001400008002000000000000000000000000010000000000000000000000000000021000100001010000000000000000000000000000000000000000000000000000000000000000000002100080200150000010001041c01000000000000000000000000000000000000000000000100008000000004000000000000000000000004000000c00000000000000000042100001208046100000000120002080001006000000001030c00000000000000000000000000000000009200050014000101200001004000000000120000002029000012000208000100000000000000000068000100010000000000000000120000000008006000000060000900680001060000020000000c0000200000000000008000000004001400001100000012120054110600500000 := by decide +kernel
private theorem size14 : (block14.flatMap codes).length = 350 := by decide +kernel
def block15 : List Entry := [(1312255,28,588,[7466968280350551654455,7393199317681128816919]),(1312095,14,252,[7324024027388611870727]),(1286143,-14,-294,[7384215691679684988879,6203625176246337507321]),(1286139,35,735,[7384215691679684988367,6203625176246337621497,5170606398453672267719]),(1271295,-98,-2058,[4008745249362797611703,4004421793462823898455,3990590113055735237982,2823848187139895545191,2810016506732806884718,3843018394742405943126,2662444788419477589862]),(1267455,-378,-7938,[5119873345352796160955,2758726132646541476798,5189048639752375583703,6226677990033067296123,6079139010657904969150,6355196302131913770478,6365028574966755575415,6350926678581018052222,6004490791300614801118,3939569954963218188731,2758996348640289835453,4008745249362797611479,2828171643039869258215,4824459726694926994333,3643886120311600663454,4824729942673575857067,2463582729967321172910,4820119370185549499349,3639815979795971525590,2459242373473043172326,6005050222800921644157,7467473879794451172539,6360669231248709471447,2685497602206207266109,3989779464847997750846,5996099305399929491061,5180365840134355766935])]
private theorem pass15 : block15.all (inspect words2) := by decide +kernel
private theorem bits15 : bitsOf block15 = 0x20000000020000800000000000000000000000000000000000000000000000000000000002000000000000000160000002001120000002000010000000000000200000000000000000000000106011200000000020002000001000800080000000000000000a00000000008044010002000100020000000000000000000000002140000012401180000000000000000002800000208022000000000000200000040000204001000208000000040a08000001000208000000000000000020002004000000400100028000000040010002800a80000000000000000000000002000800200080000000000022008800000000000000000000004400000000000000000000000000000000000000000011404000000040004000000000000000000000000000000000000000000120002084080004848006000000010000000100000000000000000000000100000080060080006000000000000000000000000000000000000000000000000002080480000000800000000000001000000040000100001000000004040000106020000004080000800006000000000000420124808000420208008000000104000008000000000000000000000000000060004082080020000000800000000080000400000000000000000000000000008002000000000000000000000002000000000000000000000000000400000000000000000000000000001180440000000000000004000000400044000010000000400100028000012000200400000160000000800000000480060000000000000040000102001000208002040000106000000004080000800006000000000080440120008001020008080000000044020000800000000800000000000001000000010060000100600000000088000000008006000000600000000000000000000600008000000402000480000000020000000000000088000000000000000000600040020000008000040800000020000000880000000000000000000000000088020000000200000000000000000000000000000000000000000004000000000000004004000000400100000000000040010000000c80000000000000000000000042000801248480000800000120048000000000080000000000000000000000002084800040000000800000000080000200000000000000000000000000000004080000008000000000000002080000000000000000000000000000000000008020048000008000020800000040000000880000000000000000000000000008040000000200000000000000008800000000000000000000000000000880000008000000000000000000000000000000000000000000000000000000000000100000000000000100000000000000010000000000000000010000000000000000000000000000001240000104000000000000000400000104010000001000000100000004000100400100000000000000800200000020020800000000000000000001004080100000802204000011200000000408000204800000000000000120000002080022040800000000010000800000000000000000000000000040004120000000004120000000020800000004800200000120000000000000000000000002000000000480000000000002000000000000000000000000000000000100012000800002040800000000002002080000000000000000000000000000020000000000000000000000000000000000000000000000000000000000400000004001014000100000004400000011410000000000000400000000000000000042000004000042020804000000002080000208000000000000000000000100002080060200000000800600000000060200008000000600000000000000000004080000000002000000000020009480000000000000000000000000800000400002002080800002020800800000000004800208000004800000000000000000048002080000048000000000000002080000000000000000000000000000000004080400000002000000000000000080000000000000000000000000000000000000000000000000000000008000000000000000000000000000000040000020000000000c080021400000000000000000040004000001400000000000000000000280040000000082000208000000020000000000000408000000000000002001020040880000040200008000000000040804080000028000000000000000000080020800000480000000000000020000000000000000000000000000000000000480060000000004800600000000000000100010000000000000000000000000000000000000080000000000000000000000000000100000000000000000000008000800000280000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040140000000040000000000000040000000000000000000000000000010000008040000102200000000000020040800000000000000000000000000002000048002000000040000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000480000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000600010008000000000100100000000000000000000000000010000000000000080000000004080 := by decide +kernel
private theorem size15 : (block15.flatMap codes).length = 567 := by decide +kernel
def block16 : List Entry := [(1253371,-84,-1764,[2823848187139895543614,5096820531566066486201,3916517141176488512442,2735943534853560159164,5170606398453672266695,6203625176246337621369]),(1252187,21,441,[7254475079573612216732,7384754013120118753673]),(1251227,42,798,[6079409226651653325226,7255118953603226091974,1641852780067544843146]),(1251071,84,1764,[2758996348640289833405,2758726132646541476286,2828171643039869256167,6355196302131913769454,7177228142273710736331,5992314179396106406362]),(1251039,-21,-441,[2758996348640289833404,5992314179396106291672]),(1250809,21,399,[2685497602206207264042,2823848187139895428646]),(1249119,-56,-1120,[6356110392155275886781,7462915040701017587943,2827901427046120898990,2758996348640289833446,5170606398453672264587]),(1248763,-42,-840,[5175807001040922297643,2823848187139895543086,7389416294266935133735])]
private theorem pass16 : block16.all (inspect words2) := by decide +kernel
private theorem bits16 : bitsOf block16 = 0x20000002000020000000000000000000000000000000000000000000000000200000000020002000000000000000000000000000000000000000200000000000000000000200200000000000000000002000000020002022800000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000000000000000000000000000000000000000000000000000000000800200000000000000800020000000200002002088800000000200008002000008000000000000000000000000000000000000000000000000000000100000000000004000000000000000000000000000000000000000000000000030200000012000e00000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000001008001000040000000000004c00000000000000000002000000000000080010000000000000000000000002000000000000000000000000000000000000000000000000480000020000000200020000000001001000001001000100000000000000000000000000080000004000000000000000000a000000000000080008000000000000020000000000000a00000000000000000000000000000000040110000000000000000000000000000000000000000000000002000000200008030200000000000000020000000000000000000000000000020000000002000800320000000000000000000000020000000000000000000800000008000048800000000000000000000200000002000200000000000000100000010000000000000000000000000000000000000000000000000000100000000010000000000000020010001000800000000000004c0000000000010010000000000000000000000201000100000000000800000040c00000000000000000000000000000000200080000000008000808008000880aa0000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000002080000000040000000000001000000001000000000000000000000000000000080000002000000000000000001400001100000000000000001000000014000001000000040000000000000010000000000000000000000001000000000000000800000820a00000000000000000000000000000000000001110000000100000010000880420000000000800608000000900000001000000090000000100000000000000660000000000008000000000200000000000000020a00088002000002200000000000000000000000000000000000010000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200002000e00000000000000000000000000020000000000080000000000020004200040c00000000000000000000000000000000000000004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000400100000010000000000004000100000000000000000000020100000001000000200040c000000000000000000000000000020002000000a000000000000020a0000000a00000000000000000000001000000000000040114000000000000010000000010000400000000000000000000000000000000000000000000000000000000001000000000000010000000000010000000000000000000000000000100000000000000000000000014000000000000000040004000000400140000000000000000500000000000000004000000000000000000011404000000000000000000000000000000000000000000000000000000000000000104000400004040010000005000000000000010000000100000010000000000000000000100000040004400500000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000041000000000000000000000000000000000000000002000000800200000000002000000200020000002000000000000000000000020002002800000000000000011402000000000000000000000000000000000000000000000000040004000000400000000200002020000000000000000000000012000600821600000000002a000000000000000000000000000000000000000016000000000004001600002020000000000000000000000000000000000000111005040016000001000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010040000000000000000000010000000100040040000040000000000000000000000000000000000000000003020000000040c0010000c000000000000000000000000000000000000000000000000001000c0020004c0030000000000000000000000000000000000000000000000000000000000000000000000000000000030208000000000001000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c0000000407000440010000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size16 : (block16.flatMap codes).length = 371 := by decide +kernel
def block17 : List Entry := [(1218271,-7,-147,[6056357468396090130936]),(1216511,-70,-1470,[7255390225128141046207,6079410282182819922423,7251066769228167333183,7384754013120118752975,7384215691679684987791,6056357468396090248180]),(1216351,-28,-560,[7255120009134392688815,7384215691679684985487,6056087252402341774068]),(1215999,21,441,[7251066769228167333167,7384754013120118752847]),(1215995,-21,-441,[6130126430295438869234,7384754013120118752335]),(1197311,70,1470,[6153179244082168545395,7467473879794451169435,7457171895626452910283,7388875862037846507911,6134803493275371520434]),(1185503,14,294,[2758996348640289833276]),(1183743,42,882,[6079410282182819922295,7462915040701017702839,4899106891068466217783]),(1183583,70,1330,[6079140066189071564917,7462915040701017702567,7461730734700009308333,2758996348640289833318,7384754013120118866571]),(1183231,-14,-294,[4899106891068466217767])]
private theorem pass17 : block17.all (inspect words2) := by decide +kernel
private theorem bits17 : bitsOf block17 = 0x114000000000000010300000013000701140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002000000000000000000000000400040020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000000004001400000000000000000000000000000000000000000000000000000004001400140000002000000000000000000000000c110000000000000c1000000c0100008000800000000000000000000000000000010000000000000000000000013000000100000000000000200000000000008011400000000000000000000000000000104000000000000000001000000000000000000000000000000000000000000010000001010000c00140000010008000400000000000000000000000000000014000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000100000000000000000000010000000101000000100000001000000040000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010100000000000001000000000000000000000000200000000000000000000000000000001100000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100000000000000000000000001100000100000000000000000000000000000000101080104000000000000001400000010000000000000000000000000000000001100000000008100400000104000001000000001000000001000000000000001100000040000000040000000000000000000000000000000000000000000000000000000000000000020010000000000000000020000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000001010101000000002000001000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000008100c000000000100010000000000000000000000000000000010000001200000000000000000000004000000000000000000000000000008000400000000010000000000000002000e002000000000000000000002000000000400000200010000000c08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000500040000000000000000000c0000008000020000000000000000000400000040004000000000000000000000000000000000010500000000000000000000000001040000000000000000000000000000000001050100000050000004000040404000000000000400000000000000000000000000000000050000008100000040044000000000000000000000000000000000000000000000c0000000000000000000000000000000020000000000000800000000000000000003000000020003000000000000000002000000000000080104000000000000000200000000000200000000000000000000000000000008000000000000000000000000000000060000000c0000000c0100000c000089800400000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000080840000004000000002000000020000000200000000c88000000000000080000000c08000000000000000000000000000000000000000030103000000000000000000000000000000000200000020000000000000000002000001010000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000001010000000000008000001600000000000000000012000600000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001000040000008000600048000000000000000010000000000000004000000200000000000000080000000000000000000002000800000000000000000000000000000308080081008800200000020002000200a8000000000000000000000001000002a80000000000020800000000000000000000000000000002000800000000000000008082808000200000001400020100000000020000000020800000000000008000000080000800000000000000000001000000000000000000000000000002000000800080002800000016001200020000000000000000a80000120000000000000000000000000000018001000000000080860000000000800180004000000000100000000000000000200020020848000020e0800800000000280000000000000000000000000000 := by decide +kernel
private theorem size17 : (block17.flatMap codes).length = 357 := by decide +kernel
def block18 : List Entry := [(1183227,28,560,[6130126430295438869106,4899106891068466217763]),(1182559,-21,-378,[6079140066189071564853,4898566458839377477909]),(1182203,-7,-133,[4899106891068466102563]),(1182047,7,126,[4898566458839377477893]),(1182043,-7,-112,[7384754013120118751241]),(1181327,-7,-84,[7315647332322287910918]),(1181083,-14,-168,[7389416294266935132165]),(1180927,-14,-294,[7388875862037846507783]),(1172991,-168,-3528,[7467509767854115472063,6360705119308373770999,7394011021420032902495,6066168639334105171446,7380159285968023799471,7172366365174895168175,5991775849741547686645,7168059798544604941423,6065538474053042916852,1634036572033697140334,1551331475083748396778,4811472458627193982805]),(1167231,-154,-3234,[7471833223512497275359,6365028574966755574267,5995829089421280625658,7401776564454279824847,7402657932978388420159,7171825933202497948111,5991235417769150466553,1637802706691590147022,1568880727434763389916,1568610511456114527210,7329123298967825370271])]
private theorem pass18 : block18.all (inspect words2) := by decide +kernel
private theorem bits18 : bitsOf block18 = 0x1160000002000000100000000000004000000000000000000000000011600000000000002000000001000040000000000000000000000000002000002480000042812202000000000000048000004080000000000000000000000000100000000100004000000000000000002000000002000080000000000000000020000000000000800000000040012482000040000000080000000000000000000000000002000080000000000400040000014282000080000000000000000000000000000000000000000080000008000000800000000000000000000000000000000000000000004000000000000020000000000000000000000000004001004200100124804204000000000000000000000000000000000100000000001001240000004001000000000001040000000001000000000000001000004081020000000000800200000000000000000000000000000000000000000000000000000000000104000000000001000200000000000204001000000110002000000000000000000000000800000000000000080000000800080000000000000000000000000000000000000001020000000000000200000000000000000000000000000100000000000000000000000108000000000000000000004000000000000000000000000000002000800000000000004080000004800080000000000000000040000000000000000000100120004004000000000000000000100000000000000000000004000000000001010200000000000404000000000010002000000000000000000000000800000000000000080000000800080000000000000000100120000101020000000000000044010000000100000000000000000000400100000000000000000000000000008002000000000000000000000000000004000000000100000000000000000000080000000002000000000000000000800000000000000000000800000000000000000000000000000000000044000000000000000000000000000080000000000480020000012480000080000010004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000001040400000000000400000000000000104080000000000100000000080000000000080000000000080000000000000010000000000000000100040000000000000000000000000004000000000000000042000000000000000008000000000000000000080000000800000000000000006080000000080000000000080000000000000008000000000000000000000010800000180000010000001110000000100000100000000000000000100000000000000000000000000000002000000200000000000001020000000200060000000000000000000000000000000000000000004001040000004000000000000000000000000000000000000000040000000040000040800000040000040000001000000000000000000000000000000000048000000800000000000000000000000000100000006000004000004080000000004001040000004000000000000000000120000002000004800000080000000002001000000000081000000001040000000000040000004000000000000000000000000800000080000000000000000200000000000000000800000000000000000000000100000000000000014000000000000000020000002080020000000020020020800800020080120000000001000000000000000000000000000000000000000000000000080000000000001000000000000000000000000000000000000000000800000000000000000001020000000000004000080000001000000000000800000000004000000020001011600000000000000000000000080000000000000000000000000000000000012480000000080000000000080000000000080000000000080000000000000001420000000000000000080000000000000000000800000000000000000000000200080000000000000000000000700090000000000004000000000000001000400000000000014280002022002080080000004081020000002000000000000000000040000004000000000000000000000004000000000000000000000000000011600000000000000000000000080000000000000000000000000000000000002480000000080000000000080000000000080000000000000000000000000000000040010004000000000000000000000000000000000000000000000000000002000000000000000008000000000000000000000010000000500000000000002000000000080000000000000000000000000010001000000000000000000000000000000000000000000000000000000010000000100010000000000014504000000000020008002000800000000000000000000800000080000000000000004200000000000000000800000000100000000000000100880000000000002011240000000008000000000000000000000000000800000000000000800000001000000100004000000040000000400000000000000002a0000000080000000000400000000000000000000000000000000000000000100000000004800000000008000000000000280000000000002000004000000000201000000000000030208000000800000000000000000000000000000000000000000000028006000b20000000000000000000010010001000000000001000100000020001000000660 := by decide +kernel
private theorem size18 : (block18.flatMap codes).length = 427 := by decide +kernel
def block19 : List Entry := [(1155071,98,2058,[7462916096232184300031,7389417349798101731135,7176689820833276971983,5996099305399929490425,5991775849741547686906,5987182178119616515068,5996924739562945335033]),(1150975,-7,-147,[5996099305399929375736]),(1150974,7,147,[5996099305399929375672]),(1150847,28,588,[6078495136628291092988,5991235417769150466552]),(1150463,7,147,[5991775849741547571960]),(1150462,-7,-133,[5991775849741547571896]),(1140223,70,1470,[6360705119308373770871,5180401728194020066135,6066168639334105171382,4004421793462823897431,2823848187139895544167]),(1139039,-28,-560,[5180401728194020065603,4008204817390400389654]),(1134463,70,1470,[6365028574966755574139,5189048639752375583547,2827901427046120899390,4008745249362797611323,2828171643039869258045]),(1133167,-42,-840,[6365028574966755573817,5189048639752375583001,4008745249362797609242])]
private theorem pass19 : block19.all (inspect words2) := by decide +kernel
private theorem bits19 : bitsOf block19 = 0x102000000120006022a0000000000000200000000200008000000000000000002000000000000080002000000010000000000010000000000200000000000000000000000200008000200000001000100000000000000000200000200000008000000080000488e80080000000000000000000000008008200000000000000000010000000100010002000000000000000000000000000002280000000000000000000000000000000000000000480080000000000080002080000000000000000000000000000000000000000000000000408080008000280000080000000000400000040090080000000004409000000090000000a880000000000000000002000000000000080002000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000004000010010000000000010000000000000000000000000000000000000000000000010080000000000000000000080000000000000000000000000080000000000000000000000000000000000000000000200010000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000080000000000000000000180080000000000000000040010000000000000000000000010000000400000040000000081000200000000000000020000000020000100020000000000000000000000000000044000000000000000000000000000000000000100000000000000000000000040000000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000c0000000000000000000000000000000000000110100000010000000100000000000010000000000000000000000000000000100000000000000000000000000000010000000080000000000000000000000210000000000000000000000000000001000000000000000080000000000000020000044010000000100000004000000000000000000000000000000081100220000000000000000000000000000000000000000000000000208000008000000000000000000000200000120000000000000012000000000000000000000000001000000000001200000000000008000000000000000000008008000000000000000000000000000000080000008000000000200000000000008000000002000010000000000012000000000000000000000000000000000080000000000000040000002000000000000020000000001000000000000000000000000000000040719082001010200090080000008001009000000000000100e8008800800600008000000040000004000000000102000800000000010000008002000000000000000000000000020000000001000800020000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000004000000800000000020800000000820000000000000000000000000000010000000001040001040000000001000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000010000000000000000800000000000000200001000000000000000400000000000000000000000000000000100a0000000000000000000000000000000000000000001000000000000000000000000000000000000000004000000000004000000000000000208000000000000000000000000000000000000000000080060000000000000000000000060000000000000000000000000000000200080000000000000000008000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000002080800000000000800000000000000000000000000000000000000000000000000000000200080000000000000000100000000000000020000000000004000000000000000000000000000000001000000020800000000000000000102020002002b02000100000000820002000000000002000000000000000000020000000000800800000000020800000000000000000000000000000000001000000000000002000000000000000000000000000000020000000000000000000000000002080800000000000800010000000000000000000001000000021000170001000100820001000000000000000000004800600000160000000000000001000000000000000100000000000000002000000000000000800000001000000100000000000000000000010001000002000080008000002800010001000000000000000000000200000000000202080000000000000000000000000000000002000000000090000000000000000000000000000000000080000000000000000000002004000000000020000000001000000000000000000000000000000000000012000000200000400000000001000000000000000000000000000000000000000000000000000000000000100000000000000000000000101200000000000100000000000000000000000001000004000000008000044800000001000000000000000000000400000000000400000080000000000000000000000040000090000000000000020000000000001200080000000000000800000000060000000000000000000000000000001000000000000000000000000200000000000000 := by decide +kernel
private theorem size19 : (block19.flatMap codes).length = 364 := by decide +kernel
def block20 : List Entry := [(1132319,-28,-476,[5189048639752375583267,2827901427046120899110]),(1132207,-42,-672,[6365028574966755573845,2818984299252425113926,5189048639752375583253]),(1132151,-42,-756,[6365028574966755573859,7246201825809530306950,6069951658656335872418]),(1131775,14,294,[6069951658656335872436]),(1131774,-14,-266,[6069951658656335872404]),(1123839,-84,-1764,[6360164687335976550519,2823848187139895542119,7251065713697000735143,6070762310986235330997,6066168639334105170358,7181551598173684449995]),(1118123,-14,-266,[2823307754910806917404]),(1118079,-28,-588,[2828171643039869255997,2827901427046120898878]),(1118047,14,280,[2827901427046120898862]),(1118046,-14,-252,[2827901427046120898858]),(1116159,-7,-147,[2828171643039869141303]),(1115999,-14,-252,[7255118953603226091559]),(1115935,7,105,[2827901427046120783910]),(1115823,14,210,[7255389169596974448677]),(1115647,7,147,[2823848187139895427367]),(1107455,28,588,[7394011021420032901471,7467509767854115471935])]
private theorem pass20 : block20.all (inspect words2) := by decide +kernel
private theorem bits20 : bitsOf block20 = 0x1000000000000000000000001000000000000000000000001000000000001000200000000000000010000000000000000000000000000000000000001000100020000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440000000000400400040000400000488000000000000000000000000000000000000000000000000100000000000101050000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000000000000c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000180020000000000000000000000000000000000000000000000000020000000004000000001000000000000000000000800000000000000000000000000004002000000000000000000000000000000000001000000000000000000000000000001180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000180020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000400000000000000000000000000000000000000100000000000000000000000040000000011000000000000000000000000400000000000000040000000440000008000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000202000000000000020000000000000100050000000000000000000000000000000000001000000000000040000000000000000000000000000000001000000000000000000000000012000001000004040000000000000000000000100000000000000100000000000000000000000000000000001000000000000000000000000200001000000100120001010000000400000001000000000000000000000000000001000000010000000000000080440004001070000000001000200000000000101020170010002001802288042000000000000000000000000000000000000100000000000000000000000000000124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000c0000000000080000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000400000000000000000000000000000004012000000000000001000004010000040e0000000000000000000000000000000010000000000000000000000000000000100000000000001000000000000040000000000000000020000000001000800110000000000000000000000000006000a00000000000000010000000000000101000000000000000000020000044c008400000000000001040000000409151004000100000000000000000000000000010000000000000000000000000000011400000000000000000000000000000104000000010000000200010000000210400000000000000000000000000000000600000000000100000040008400101400100000000008001000000102080000240000001000020040000004205a00444000000000000000000000000000000000000000000000000000000000000001000000000000000402000000000000020000010000000000020000000000000000000100000000000000000000000000010000000000000000000000000000011400000000000000000000000000000004000000010000000200000000000000400000000100010000000000000000000000010412100600020000000000000000000000010000000000000001000000020013000100000000000000160000000000000000000000010000000000000000010000000000001600000080008000000000110000000010000001100000004000000003000000000080002800a00040000000000000012000000200000000000001000000000100000000000000000000000002010002000000000000002000000002000200031700010100010401000000000000000000000000000000000400000000000101000020000400100000000000000000000000000004000000400000001201040420000000400400000000000000000002000000000000000100010000000000000000000000008000000000000003000800000000120100042001010005001100028100004800200000000010100000001000700184001000400000008081000040608044c010000040000040100000004000000410000000000080001800200000000000e000000000 := by decide +kernel
private theorem size20 : (block20.flatMap codes).length = 371 := by decide +kernel
def block21 : List Entry := [(1106431,-28,-588,[7394011021420032901463,7467509767854115471927]),(1106271,-14,-266,[7394011021420032901191]),(1102079,42,882,[7329159187027489669207,7388876917569013104967,7324835731127515955735]),(1099711,-14,-294,[7471833223512497275195]),(1099551,-14,-252,[7402657932978388418603]),(1099383,-14,-266,[7471833223512497274909]),(1099199,28,588,[7467509767854115471419,7394011021420032901403]),(1099007,14,294,[7329159187027489669151]),(1091071,-28,-588,[7466969335881718251583,7393200373212295414047]),(1089535,-42,-882,[7462916096232184299903,7389417349798101730111,7315648387853454625087]),(1088351,28,532,[7462916096232184299623,2758995293109123236262]),(1087995,14,252,[7389417349798101729831]),(1087391,42,840,[7462916096232184299581,7389417349798101729565,7315648387853454623006]),(1086973,14,266,[7389417349798101729579]),(1085439,14,294,[7255390225128141046079])]
private theorem pass21 : block21.all (inspect words2) := by decide +kernel
private theorem bits21 : bitsOf block21 = 0x100000001000100010000000000000000000000000000022a000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000100008000000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000040000044400004045554a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000100000000000000000000000000000008000000000000000000010000000000000000000000000000000000080000008a000a000000000000000100000000000200000000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000400000000000000000000000000000000000000000000000000000800000000000001000000000000000000000000002000a0000000000000000000000000400a8000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000444a880000000000000020000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000100000000000000000000000000000000000000000000080000000000000000000000000000000000000000e000c000010100000000000001000000040000000100000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000001001000000000000010100000400000003000000010100080110000001000000011000000101000fe110c00700000510004041110000001000000000000000100002000000000002000000000880000000000000000000000000000000000000000000000000000000000000000120000000000000200000000000008000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000200000000000800000000000008080000000000000000000000000000000a0000000100000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0048000000000000004000000444101a200000000000000000000000000000000000000000000000000000000000000001140000000000000000000000000000000000000000000001000000000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000e0030007000000000000c000000000000040040000000000000000000000000000000000000010000000000000000000000000002000000000000030000000000000c0000000100000000030000000000000c40000000000000000000000000000000000000010000000000000030007000004000000011100000000000000000000000000000000000080000000000000000200000010000000000000000000000000000000000000000000000000000000000160000000002000b000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000002000000000000030000000000000c0000000100000000030000000000000c4000000100000000000000010000000000001700010401100114010001000100000000000000000003020001000000000300000000160010001001000100000000000001000100010000000100000000000000000100010001008000000000000000000000100000020000000000000800000000000000000000000000800000000000000200000022020000000000000302000000000000000000000000000000040000000000000420000002020000002000010002010004200000020200000000000000000000020200000000000002000001000000000202005000400000000000000000000000000000000000000000000100000000000000000000000040000001000000010002000100000000020200000000010000008000000000000000000000000000040000010000000000000000000000000000008000800080000000010000000100000000104000000000800000000080008088000800e8000000110004441010000011000000000000000000008000800080a8000800a0000000 := by decide +kernel
private theorem size21 : (block21.flatMap codes).length = 350 := by decide +kernel
def block22 : List Entry := [(1085279,14,280,[7255120009134392688687]),(1084927,-14,-294,[7251066769228167332143]),(1048575,14,294,[7471816335013831614463,7471529230535573483519]),(978431,-245,-5145,[6056948574625021921278,7329142298528824118751,7255356448129866223087,6153162355583502994939,6079376505184545099261,7324818842628850405055,6144515439918085000951,4899073114070191394749,4968535504703705010135,1426814685678296846302,4894749654304747114471,1353028835279338950638,7402641044479722869727,7471816335013831726719,7237235088821078677999,6056931686110313273853,1500583647622943841245,7246135327071412526447,7311004050720427305439]),(946399,-7,-119,[3718195514180515237190]),(945663,140,2940,[6056948574625022035838,4972858964469149289403,4899073114070191393725,3718482619172156296126,4968535504703705009111,4894749654304747113447,6153162355583502994811,6079376505184545099133,6144515439918085000823,6213688619148209770199])]
private theorem pass22 : block22.all (inspect words2) := by decide +kernel
private theorem bits22 : bitsOf block22 = 0x688080008000000080000000000000008000000000000000000000000000000080000068000000801220208020000000125a200020800080008020802000000080000608122028000000080020000000152a2000080028002800080020000000000008802000000020000000000000001880000000000000000000000000000080000666125a2800152a2080088028800000088020800080280008002000000000000840208000001800000000000000208000000000000000000000000000000000048010800000280000000000000028000000000000000000000000000000000008802000000020000000000000002000000000000000000000000000000080000000144040000000000040000001134c4800080040004800000040000002000000804000000020000000000000010000a000880000008080000000000000000008006000000000000000000000006008000000000000080000000000000000000000000000000000000000040004c0800000000000000000000000000000060802800000a00020080000808000004000000080000000000000000000000008000000c80000000000000000000000c000000000000000000000000000000008000000c0800000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000143c4080134c4800088040000000000040800000480000004000000000680020400800000000a0008800000020000000000000008000000000000000060802000000a00040080000808000002000000080000000000000000000000008800000c8000000c0800000000000000000000400000000000000000000000000000880600000006000000000000000000000000080000008000000000000000080000000000000c0000000000000000080000000000000000000000000000008000000c0000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108040004800000000000000480000000000000000000000000000000080008000000000a080000000000000a000000000000000000004000000000008000800a0800000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000800a00000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000c00000000000100000000000000000000000000000000000000000000000000000000000008000143c00004080077020806000400000004080000000006000400000000000000040080000008042000000200000002080000000000000000000000000000012200000020088004020808000000000080080000000000000000000000000002000c80020000000000000000004000000000000000000000000000000040000000048002080000048000000000000000000008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000002000c000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408000144010800400000020400000000000000800000000000000000000000000000240000000400000000000000000000000880000000000000000000000000000006000a0800000000060000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000088000000000000000000000048000000000000000000000000000000000000000000000000000420000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000040804080000028000000000000000000000000000000400000000000000000800000008000008800000000000000008000000000030000000000000000002800a000880000000000000000000000280000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000068000000000000000000000000000000000000000000000000010000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000400000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000010000000000000000000000000000000000000000000000000800000000000 := by decide +kernel
private theorem size22 : (block22.flatMap codes).length = 434 := by decide +kernel
def block23 : List Entry := [(944479,-84,-1680,[6153162355583502992730,6056408138288870819178,6144515439918084998742,6056948574625021920870,4967184420417451543189,2610597110563133934246,6143164355631831534677]),(937759,-42,-798,[4893398570018493645738,5931818526298519061958,3717401754986713663942]),(937647,-77,-1617,[3861730860265025782682,2662765678413068993436,4876104747174517228486,4968535504703704893849,2588979827953713236380,3695784472377292966314,6144515439918084885561]),(937215,56,1176,[7471814223951439544795,5995876592719499838442,7401795564016340256199,7171838599816968358350]),(929279,-154,-3234,[4899073114070191391677,7471273791995085538267,4894749654304747111399,5996957461028048159723,5987770117753986827246,7402335995971691562471,3718482619172156295614,7466680120342955379163,7172649248024705845726,7168055576402774673902,6152351707633400630395])]
private theorem pass23 : block23.all (inspect words2) := by decide +kernel
private theorem bits23 : bitsOf block23 = 0x200080000000002000000000000000000000000000000000000000000000000000000000200080020000000000000000000000000000000000000000000000000080800000088000000000000000000000000000000000000000000000000000000000000000000000000000000100012000000100010000008000010000000120000000000000000000000000100010001000102000000000080010000000000000001020000000000000000000002000a00002000a00000000000000000000000000000000000000000000000000000000000000000000000000000010000001000000400000040000000000000000000000000000000000000000000000000280000000000088000000000000000000000000000000000000000000000000030000000000078000000000000000000000000000000000000000000000000000000400000000000000000000100000000000004000000000000000000000000200000000000008000000000000000000000000000000000000000000006001220280102020802a000000000000000000000040000004000000000000000010202000000000002000000000000800880000028000000000000000080000802a000000200000000000000000000000000001000000100000010000000000000000000000000000000000000000012000200000000000000002800000000000000000000000000080000000000010200000000000200000000208000000000000000000000000000800000000000020000000000000000000020000000000200120028010202080220000000000002000000000000000000003000000000000000000000000000788800000000000000000000000000060012002800400000000000004000000800200000000000000000000600000000010202080400000040000008000000000200000000000000080000080080000802200000288800080020000002000000000000000000000001000000010400000000000001000000000000000104000000000000000000000000000000000000000000000000000000140040010400000c4000000000000800000080020000002000000000000000010404000000000004000000000000880000000060000000200000000000000804600000460000000000000000000000000000000000000001040400020000002000000000000000040000000000000000000000000000080420000060000008206000004600000000000000000000000000000800000000060000000000000006000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000004000000000100040000000000000000000000000000000000000000020000000000020002000060a0000200000000000000000000000000000000000001020000000200000000088000000000000000000000008000000000000000001000400000000000000000000000001200000020000000200000000000000000000200000000000000000c00000000000000000000006ca0000000000000000000000000000000120000002000000000000000000000002000000000000000000000001200000102000002201000400000000020000002000000000000000000000000200000022000000000000000200000000000000000000000000000010001040000000400000000000000000000000000000000000000000000000000000000000000000000000000000000001400000040011010401000000000000000010000000000000000000000000001040100140000000400100000000000000050000000400000000000000000000460100000001000000000000000000001000000001400040104011014400000000000000040000004001000000000000000000000400000000010000000000000480000000012000000000000000000000000000060440006001000000050000400120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000400140000000000000000000000000000000000000000000000000000000000000000000000140000004000080000000000000800004000000000000000000000001400020104011014c0000000000000000000000400100000000000000040004040000004401000000008080028002000000200000000000000000000200008000000002020080800000000000000000000000000000000000000000000000000000000006800200000000000000000000000000000000000000000600048004068400006001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000028000040004000001c0000000000000000000080000000c0220004001000000030000400140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c8028000040200004001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size23 : (block23.flatMap codes).length = 413 := by decide +kernel
def block24 : List Entry := [(873727,119,2499,[5180384839695354512283,5174693415388371321757,5106886085530330694611,5100924441122536899555,2748964571690343547878,6360688230809708217467,7470970854550448997607,4004404904964158228891,3994102920490336340382,2818122985789339158958,4008728360864131943483]),(871807,210,4410,[7471814223951439545019,7462590992583622083262,6365009575405697843927,7402638933417330689371,2827327218091492066670,5189029640191317853783,1647020661155482257006,4004404904964158343831,7176738375541503511211,7167515144173686049454,3921685030510755269302,5996164752729927273173,4008728360864132058199,2818106097033038482734,1637797428760899178030]),(859999,196,4116,[7458285481019304264157,7457997320963578347998,6351480832473562563051,2750315655976597013436,5175774279573814068167,1647020661155482256334,6005622320725244724186,3921685030510755269050,2745705095809758087612,7181332047676817492427,6005352104731496368601,1578097638672574138844,1577827422693925276138,5992383844470088748153])]
private theorem pass24 : block24.all (inspect words2) := by decide +kernel
private theorem bits24 : bitsOf block24 = 0x110001202000102002002200000000000000000000000000000000000000000000000000000000000000000000000000000000000120000010400120208000000140000000801100000020000000000000000000014000001020102002800000104011000000000000800200000000000000000000800000008022000000000000002000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010080000124802400000000000000000000000000000000000000000010400060200000004000600000000000000000000000000000000000000000000400040280010000800200000000000000000000100000000000004104000000102000012000006000000480000000000060000040001020000040020800000000000000800000020800800000000000000010000400000000014000000010200000040200004000000280000000000000802000880020000002000000000080080080000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000001200021028000000000006000000001200020800000000000000000102000001040002120800000000000010200006000000280000000000000002040000020040000008800110000004002000004020000880000000000000000000120000010200000220000000000000004800000408066000000000000600120000001000000000280000000000004000001040080020800000000000060100000001020000000020800000000014000080040000002800000000000000020808000028008008800000022000002080000028000000000000000000000000000000000000000104040000000000011004400000000000400000000000000014000000000048002040000000000000004000000000000080000000000000010000080000040012000000010400000020400002000000480000000000000004200080020008004000000000400000000000002000000000000000000000000100000001040000000040000000040812000000020000004800000000000000040000000020008000000000024008004000000020000000000000000000000800000080060000006000000006000000600000000000000000000000000000000080000008000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000104000000006000000600102000010200000000000000000010200000002011006200000000000000408001200280000000000000002000010000000040010002000001204000000008000000080000000000000000000000006000000000102020800000000000000600000124810200000000000000000000000000000000000000000000000000000000000000000000000000100001200000102000000000880000014000000008010002800000000000000020000202000000008000000000000202000000000000000000000000000000000000000001400000000011000000000011000000000001400000000000000000014000000000110000000000000000000000000008000002080200000000000010000000020000002000000000000060020000008000000080000000000000004200000400010002000000000000040000000000000400000000000000000000012010400000012000000002080000000000208008000000000200000000000000010404000000000004000000012484800000000004800000000000000000000200040000010002000400000000400400008000000000000000000000000000800200000000000000000000000200000000000000000000000000000000000000000000000000001100104140000000000000000000000044010400000000000140000000000020000000040800000000000600000020840000000000000000102010200000014000000002800000010200408000000004000400000000000040010000000004000004000000002002000008000000800000000000000000000000000002800001200060000000000000000000000000000000000000000000000002000000048480000800000000000000000000000000000000000000000062012082800140060004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000104000000000000000004400000000010000000000000000000000000000000002000800000000010084000008000002000000000000000000000080020000010000800200000000200400008000000000000000000000000000080400000006000000000000000280000000000000000000000000000000000004814084080120000002800000000000000000000000000000000000000000000000080000048000000000000000000000000000000000000000000000000000800600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size24 : (block24.flatMap codes).length = 525 := by decide +kernel
def block25 : List Entry := [(859643,112,2240,[7458285481019304264381,6351480832473562563303,5175774279573814068139,2823814410141620716462,6052334847911928219110,3921685030510755269078,2745705095809758087654,7177278807770592136299]),(840959,98,2058,[7393994132921367347871,6213690730210601943795,6066119029352288174838,7467492879355449918559,7462071671283807110255,7245341567877610948783,7314499969398727724079]),(827391,49,1029,[7389383572799826904047,6209080170089061385213,6135294319629705628158,1491396303835499695067,1565165266504922533499]),(827231,42,882,[7389383572799826903503,6209080170089061384697,6135294319629705626106,1422221013542982749130]),(826879,-70,-1470,[7458285481019304264431,6351480832473562563325,7389383572799826903983,6135294319629705628150,1643255581259684335211])]
private theorem pass25 : block25.all (inspect words2) := by decide +kernel
private theorem bits25 : bitsOf block25 = 0x200000000000000000c000000000000000c00000000000c000000000000000000000000020000000000c00000000000000000000000c000c00000000000000000001200000102000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000100000002000004000000080000010000000000000000000000000000000000001000040000000000200008000000000000080000000080000000000000000000000008000000080000000000000000010000000000000401040000000000000000000020200000000000a0000000000100000200140004000001101840000001000002042000040000042000000000000000000104000000000000040000000000000000000000000080000000000000000000046044004200100000000000000000000000040000000000000000000000000000000000010400000000000000100000002000101040002000000010000000120000000000000000080000100000000000000000000000000000000000000000000040004400000000000000006000000000100000000000000000a00000002000008000880000000000002000000000000000000000000000000000011200000000000000000000200000000112000000000000000000000000000001000000000000000100000004000000001201001808000000000400000000000010000000100000000000000040000001020000000000101088004000000000000000000000000000000000000000000000000008000000008000000000000000000000010000000010000000000000000000000400000000408000000000000000000004000000000000000000440042401000000004000000000000000000000000000000000000400000000040404420004000001000000000000000000000000000000000000000000000008000888000000000000000000000000001000000000000000000000000000000000000000002000800000000000800000100000000000000010400000000000001000000000000000000000000000000000000c00000004020000000000000000000008800000000100000000000000000000000000000000400000000000000000000800000800000000000800000000000000000000000000000400000000020200040002000001000000000000000000600000000000000000000000080000420000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000008000000000000000800000000000000000000000000000000106000000000000000008000000000001060000000000000000000000020000000000000000000000008000000001000000100000040000004000000000000000040004000000000000004000000000010200000004004004a00000000000004040004000000000000000000000000050000000044000000000000000000000000001000000000000040000000000000000100000008000004000000012001200001000001200000040a08000001200000000000048a080000000000000000000000000000000000040000040400040500800000400000000000000000000000000000000a00080000000000000000000000000000000000000000000000000000200000000010400000c0000000002010430080002020802c000000002000000000000000000000000c0000002000000000000000000000000000000000000000000000000000000000000000000000000200000000000e000000000000000000000000000400000000000000000004000800000008000000000000000000000020000000000000000080000000000000000000000c80000000000000000000000000000000000000000000000000000000000000000000000000001020000000000000000400000008000000000004000800000000000000000000280008000008000a000000000000000000080000000000000000000000000000000000000000000000000020002002800000000000000000000000800200000000000000000000000000000000000000c001808100000000400000000000000000000100004000000000000000000000000000000000000000000000000000000120000004000000000000000008000000008000000000000008000000000000000200008001400000000000000000000000000000000000000000000000000000020200000000000002000000000000000000000000000000000000000000040400040004000000000000000000000000000000000000000000000000000000020000000000000000080000000000000000000000000000000000000000000000000000000000000000008002000002020000830080000020000000000000000140000000000000000000000000000042000000000000000000000000000000104004000000000000000000000000000000000200000000000000000000000046000000000000000008000000000000000800080000000000000000000000020208000002000000000c8000000000000000000000000000000000000000000204880800000000020000000800000000000000000000000000000000000000006000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size25 : (block25.flatMap codes).length = 371 := by decide +kernel
def block26 : List Entry := [(826875,28,560,[7389383572799826903727,6209080170089061384949,1565165266504922533482]),(808191,-98,-2058,[6213690730210601943667,6066119029352288174710,7402638933417330688667,6226658990472009564883,5100924441122536899427,7471814223951439545435,6064767945066034710645]),(807167,7,147,[6213690730210601828947]),(807007,14,224,[6213690730210601943121]),(804127,14,252,[7402638933417330688067]),(803959,14,266,[7471814223951439544345]),(794623,-14,-294,[6209080170089061499773]),(794463,-42,-882,[6209080170089061499257,6135294319629705625978,7458285481019304264141]),(794111,14,294,[7458285481019304264429]),(794107,-28,-532,[6209080170089061499509,7458285481019304264365]),(793439,7,140,[6209080170089061384553]),(793083,7,119,[6209080170089061384805]),(792927,-14,-280,[6351480832473562562665]),(792923,7,112,[6209080170089061384289]),(792207,14,252,[7237230866679248404508]),(791963,14,238,[7458285481019304263721]),(791901,28,392,[7458285481019304263749,7236690434450159779910])]
private theorem pass26 : block26.all (inspect words2) := by decide +kernel
private theorem bits26 : bitsOf block26 = 0xc0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000020800000000000000000000000000000000000000010001000000000000000000280000000000000010000001000000000000000111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000400000000000000000000000000000014400000000000000000000000000000000000000000000000000000000000800400000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000010000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000c000000000000044040804400100000000000004000000001100800000000000200000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000101000104000000000000001400000000000000000000000000000000000000001100000000000100400000104000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000000440000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000400000000400000000140004440100000011000000100010000000001000000000000000000000000000000000000010000000000000000000000000100000000100000010000001000000001010000100000000000000010000000000000000100000000000000000000000040000000000000000000080000000000000000002000000200000000000000000000002001000000000080010000000000000001010000000000000000000000000000000100000000000000000000000200000001000000000000200100000200000000010000000100000110000000000000000000000000000000000000000000000001000000000001010400000000000000000008000040c000460000000040000000000000000014020800000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000080000000001000000000001000000001040000000000000000000000000000000000000000000050000000100000040044000000000000000020000000000000200000000000040000000000000000003000000000000000001000000000001000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000001000000000000000000000001000000000000000000100000002000000000000000000000000000000000000000100030020000100000020000000000000000200040000000001000c00000000000003000800000000020004000000000000000000000000000000000000000000000000000007000800e00040000000000000040000000000000000000000000000000801004000800000031000000000000000000000000000000000000000000000000000000000000000000012000000020000000000000000880000000000000000010000800000010104000000000000000000020000004000800000000000000000000000010001001e0020000002004c0000a0c0c00000011000004000000001000000001400000200000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000030008000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000008010000000000000000000000000001010200000000000000000000000000000000000000000000000000000048006000400000000000000000000000000000000100000000000000000048000000000010000000000000000000000000000000004040006000480000140000000000011600000000000000000000400000000100002000400000001010101114001200000000000000000000000000000000000000000000002000000000000000000000000000100004000000000000000100000000100000080000000000010001000400000100000000000004000800200000000000000000000000000000000100040000002004000000006020a00000001000002001080100000001000200001440000020000000100000000000000000012020004800280000120000000000000400202020000800000000a000080100000068002000080010000000120006000000000200000020010000000000010002060002020000010200000100000000000000000000000004000000060150046000000206000200680100020012000000 := by decide +kernel
private theorem size26 : (block26.flatMap codes).length = 364 := by decide +kernel
def block27 : List Entry := [(791807,42,882,[7457745049046907043949,7237230866679248404590,2750315655976597012837]),(791775,-14,-266,[7237230866679248404526]),(791774,14,182,[7237230866679248404522]),(790015,-14,-294,[7181584319638787277421]),(789855,-28,-560,[7181043887666390057037,7168055576402774671438]),(770047,105,2205,[7471529230535573473279,7458035320119726657279,7384266357450303819743,7383979252972045684719,6203692734638727467003,6203405630160469446653,7466918670368734665215,7310767611499404958687,7311037827734745226879,7462595214725452245503]),(699903,-119,-2499,[7255356448129866220015,6079376505184545096189,6079089400676087972350,7383979252972045681615,6056408138288870818812,6129619779701113571834,6056121033780413811196,1504366675159299607499,1499772995293044378585,1568948285827153235577]),(696063,-238,-4998,[7458303425051082834655,6351498776505341133563,6350922456439187784446,7251032992229892506991,7389365628770053735855,7384804678617000265311,7177260863738813564527,7328568089542108858559,7181025943604412500207,7310767611499405068959,1578403742760078625501,1647579037159658048235,1647002717093504699118,6129619779701113572086,7311037827734745336927,7250458782729794440495,7176684542902586002991])]
private theorem pass27 : block27.all (inspect words2) := by decide +kernel
private theorem bits27 : bitsOf block27 = 0x12200608280000682080088000000000200008000000008000000000000012480000400080060000000081020208000000008104020000000000000800001428000000000000400080068012002800000000000000008014002000080000088001108012040081020040000008800000000004000000004000000880000014400000000000000000000000000000400080008000000080000000000000000800010080000400000400000400000081040000000008000000000008000000008000100004000080000040004000008014000000000000000000800080000000000000000800000008000008800000000000000800000000800000000000001248008000008110200000008014104000008012000002008012124800080000000000120104000000120000000020800000000000000000000000000000000060008104000600200000020000004800000000200000000000004000000000448000006004400000100020004000000000000000000000000000800080000054000000100000000000100000000000000000000000000000000020800000000001040000000000000000000000000000000000000000000000000000000000008102006000000000100020000000800000400000000000004000000080000050000800000000000000000040800000500000000000000000800000500000000012200000000081020000801200000220200000008000102080001200000000000000000001000000000000000000000000000000000020000000000000000000000000000000000000100000000000000000000000000000000020000000000001100000000000000000000000000000000000000000000000000000000000006000811000000000000000000000000000000220000048000000408000000000801400000400000000000000000000001000200040000000000080008000000081040000000000000040000000000000100020000000800040000000800000000000000000000000000000000000000000000000800000008000000000000000008000000002000080000048002008008012000100000881000000000080000000120001000000010000000000008000000000000000800000000000000000008104000000000000100040000000000000200000000080002000000080000000006000000000000100008000000000000000000000000000000000000000000481020000000000000020008000008000100040810000000020000001800000000000000100000000000000000000000000008000000000000000000000000000000000800000000060000000000000006000000000000000000000000000000000800000000000008000004000000000800000000000000000000044000000000608000000008102000000008006020808008000000004088000000006000000400001000000000000040000000000008104000000016001000000004081050400000000000000000004000000000000000000000000000000000000080000008012000000000000044000004000800004000000000080000000000000000404480000008104000000000000000000000000000002086000000000004080000000000000104040000000000040000000124848000000000148000000000101048110000000000000004000000000000004000000080080004000800000000000020000000080800008000000000000000080800000000000000000000000000000000002000000000002000000002080000000000000080000002080080000000104000000010001000000000001000100000000000080000000000080000a0a0006000000000000000000000000800000000000000000000000800000000088044000000000000100000000000000000000000000000000000000000000088000000000000000000000000000000000000000000000800000000000800000000000000000000000000000000000000100000000000000000000000000000002004000000000000000000000000000000000000000000000000000000000008008000000800000000040000000400000800000000000000000440000005000a02800810281020000000000000000280000001020040800000000088020800000800600000000000000000000000080000200200060010001000080000000000000000000000000000000000000000000000000000000000000008000800000000400000000000000000000000000000000000000800000010000000000000004000012000600280000000000000000000000000000000000000000000000000000484800200000000000000080000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000208080000000000080000000000000000050500000001000004440000000000081100000000000000020008000000000020008810800000120000001000000000000000100010000000000000000000000008000800000000000000000000008002000000000000000008000000000000000800000000001000000000000000800000001000100000000000000000000000000000000000000000000000008801200000000008000000000000000000000000032000000000000001200000000480000018000000000000001000000000000330000001000000001000000000060008000000000000000000000000000000000300000001000000000000000000000000000000000004400000000000000546000001060000000440000000000 := by decide +kernel
private theorem size27 : (block27.flatMap codes).length = 574 := by decide +kernel
def block28 : List Entry := [(673919,-14,-294,[6153162355583502991443]),(667871,-7,-119,[7462864375204136190117]),(667135,56,1176,[6079376505184545096061,6079089400676087972222,7462068504689245635053,4899073114070191391549]),(665951,-7,-140,[2758675467133557768252]),(665839,-21,-357,[6079376505184545095781,2758675467133557768294]),(663295,56,1176,[7458303425051082834651,4899073114070191391591,7389365628770053735847,6152588146596787734647]),(662111,-28,-560,[6351498776505341132889,7389365628770053734789]),(661755,-14,-266,[5171195385390987428419]),(659231,-14,-266,[6152588146596787732538]),(659119,-28,-504,[3938978857477837373526,4899073114070191391045]),(658875,-14,-266,[4899073114070191391017]),(658687,14,294,[7177260863738813563469]),(658686,-14,-210,[4899073114070191391269]),(642879,21,441,[7393132818943011147079,4810678703041227624262]),(638975,-168,-3528,[7471529230535573586943,7402353940001464731519,7466918670368734661119,7176740486603895688159,7176453382125637553135,5996166863792319450107,5995879759314061315069,5991269199147222387710,7181334158739209670271,7181602263670565850847,6005622320725244727035,4819899824099681324925])]
private theorem pass28 : block28.all (inspect words2) := by decide +kernel
private theorem bits28 : bitsOf block28 = 0x11201060000001600000000288000000000000028000000208008800000001200000208080000000000080080000000000008018000000000008000020801020000000000000028008000808000000000000000000000818000800000281000000048000000408000000000000000000004000000000000000000000880011400000000000000000000000000000000000000008000000080008000000010400000480000000000000000000000400100000000000000000000000008001400000000000000408000000000000040010000000000000000000000000080088001108000040080000040000000008000000000000001000000010000000001041200000020000048000000800000000020010000800000810000800010400000000000000000000000000000000000000000000000000000000000000000000820800000000060000000800000000000000000100000800000000008401040800000000000008000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000040800000000000008000000000000000000000000000000000000000008100028000004000000000100800104080000000000001000000004080000400100028011212200000200100002001000080000000000000000000000000008000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000004000000000000000000000000000000002001000000000000000000000000600000008000000080000000000040004000000000000000000000000000000080000000000000000000000000000000400000000000000000000000000000008000000000000000000000000000000080000000000000010000000100000000100000014001000040010000000000001200008000008100208000000000000020010000000000000000040100000000000000120000000000000000000020000000000000002001000048010000011020808100000000008000000000000000000000000000000100000000008101040000002100000000000020000000000000000001000000000000000000001248200081000000000000000000000000018000000000000000000000000000010000000000000000000000000100000000000020010000000000000000000012000000000000000001000000000000000000000000000000000000000000000008000000000000000040800006001400204000000000000000000400000040000001060000060808010000000008018000000000000000000000008000000004000208000040008002000000008002020808010000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000048000000800200000000000000000800000000000000000100000000000000020000000008010000000000000000000048008000000000008000000000004000000000000000000000000400000000010000000000210000000000000000040240000000000000000000000000000000800000000000000000000000000000000000000000004000000000000000010000004001000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000010400000000002000000000000000000000080100000000080101040000000000100000000600000000008000100000000000000000008100010014000000000401000000400000000000000000000000010000000100000000046000000000000000000000002000000000000000000000000000000000000000000000040000000001040000000001000000000000208100000000000000000608000000000000000000400000000100000000000000000000000100000000006000000000080001040004001401100440000000000000040000100040000000000000200108010000000000000000000028000000000000408000000000000000080000008002000000000000000008018000000000000000000000000000000400000000000000000000000000000000000000000000408000000000000000000000000000000001000000000001000000000000000100000000000000000608680080008000000000000000000000000000002000080000000000800080001400000000000000000000000000010000004800000000000000000000000200408000000000000000000000000000000014000000000000004000000000001468000040000000000000000000000004000084001400124040010004401000000020008100000000000000000000000000800000000000000000000000000000000000000000000000000000010000000000002001080100000000000000001c0000000000000000010020008000010000000000010000000000010000000000c000000000000000000000001200000020000000000000000000000020000000008000120000002001000000010000000012000080000000102000012000000040000000000800000000000000000000000000001200062028000012200208000000002000000000000000000200000020600001000000122000000200000000000000000000000400000000600400000000000460124800001400000000000000 := by decide +kernel
private theorem size28 : (block28.flatMap codes).length = 476 := by decide +kernel
def block29 : List Entry := [(634799,98,1960,[5188744646775451780459,2828119922011821262254,7181334158739209668190,7402353940001464616551,6355790566179710535869,7462595214725452237031,1642717260092987886237,1559727165538773977830,1647310932228301868125]),(634367,-49,-1029,[7462595214725452235007,7388809363299728836383,5996166863792319449849,5986945743503940078332]),(634366,42,840,[7388809363299728836382,5996166863792319449785,5986945743503940078268]),(607359,-14,-294,[7329140187466431938587]),(599551,-21,-441,[6355790566179710533758,2828137866041594429805]),(599391,-14,-266,[7254542633585202380845]),(599279,-14,-280,[7314512636013198131230]),(595199,14,294,[2823814410141620715821]),(593791,-14,-294,[7181602263670565847643]),(593519,-14,-280,[7181602263670565847115]),(593279,14,294,[7177278807770592133707]),(585983,-42,-882,[7471816335013831721307,7402641044479722865211,7255069343621409096254])]
private theorem pass29 : block29.all (inspect words2) := by decide +kernel
private theorem bits29 : bitsOf block29 = 0x10000000000000400000000000000000000000000000000000000000000000000000000001000040000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000000000000000000000000000000000001000000000000000000000000000000000040000000000000000000010000000000000000000000010001000000100000010000000001000000000000000000020000000000020208000000000000000000000000000000000000000000000000000000000000000000000012010400000012000000000000000000000000000000001000000000000000000000000000000100010000000a010200000000000000000000000080000102002004000000000000080000008200000000000000120000000000120208000000000000000000000208000000000000000000000000000000000000000001040000040000000000000000002080000000000002002000000200000008000000000000000000000288010000008000000001000000010000000000440004000000000040000000400000000400000000000000000000000000000000000000000000000002000000002000000000000000000000000000000000010400000000000000000020000000200000000000000000000000000000000000140000000000000000020000000200000000000000000000100000010000000440000000000000000000000000000000002000000000000000000000000000000000000000100000000000000000000000000801000000000000000104000004000000000000200000808000000080000000000010000000140000000000000040000000000200000008000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000200000000010100000000000000000000000000000000100120000000000800020000000002000000000000004000000000000000000000000000000001800000400000000000000000000004000000000003800200012002000000000000000400000000000000010000100120000000000080020180000000000000000000000000000000010000000000000000000000000000000000000008000000000000000000000000000600001006000000000880000000000000088010000000000010000000010c0000000000400000000500000000000000000000000000000001000000000208000000000000000000000000000000000000000000000020000000000000800000000000000000001000000010001000000000000000000000000000000000228000000000000000000000014000000000000000000000200000000000200000000000010000000000000004000010001000000000000200800000000a00108000000000000000000000000000000000000000000040000000000000000000020000000000000004000000000100000000000004800000000120000000000000000040014000000000000004000000000000000000200200000000000a0000000000800080000068002000000a00000000001008000000500a00100000000080800000000000000000000000000001040000000000000040000001040040000000000000000000000000000000000000001040000000040000000000040000000000000040000000000011000000040000000000000000000000040000000000200000040000000000001000000000000040000000000000000000000000000000000000100000000000100000000000000000000040040000000000040000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000014040000000000000000000010000000000000000000000000000800000000000000000000000000000000000000020002000000000000000000000001000000000100040104000000000000000000200000000000000080000003020000000000000000000100000000000000000200020000000000080020000000000000000000040004000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000000000000400100041821200004800018081120000002008000000000000000c00000000000000045000000000000000000000000000000000000000000000000000000000000000000000000080000001002000000000000000110001000000000040000000404800000002000100000010000000400000c001000000000400000000000000c00000000000000000000000000000000000000000000080400000000000000000002000000000000000002000004220000000020000180000000000000000220000000000000000000000000001000000000000000000000000000000000000000020000000000000000000000000000000000000001600000003020000000000000088000000000001000000000000000000000000000008000800480000000000000000000001000000000001000000000000000020000800000000003000000000008000000001040000001000000000000041000000000008000000200048000000 := by decide +kernel
private theorem size29 : (block29.flatMap codes).length = 350 := by decide +kernel
def block30 : List Entry := [(583103,-28,-588,[7471816335013831721559,7315310617348830087495]),(573439,42,882,[7471529230535573586815,7466918670368734660991,7393132818943011146559]),(572255,-42,-840,[7402353940001464729949,7328568089542108856670,7471529230535573586493]),(571295,-42,-798,[7471529230535573586535,2758944627612241839526,7255069343621409097831]),(571127,-70,-1400,[7471529230535573586283,7246135327071412634398,7255069343621409097789,7250458782729794439453,7323957528650494200107]),(569599,14,294,[7255069343621409095742]),(568831,84,1764,[7462595214725452349567,7255356448129866219887,7388809363299728835359,7315597722340471031871,7315310617348830087455,7246135327071412635951]),(567063,7,112,[7315310617348829970950]),(566783,-7,-147,[7315310617348829972751]),(566719,14,294,[2828119922011821261221])]
private theorem pass30 : block30.all (inspect words2) := by decide +kernel
private theorem bits30 : bitsOf block30 = 0x100010000000100000000000000000000000000000000000000002880000000000000000100000000000100000000000000000000000000000000800000000000000000000000000100010000000000000000000000000000000080000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004000000040000000044000004000000404000000004000000000000000000000000000010000000000010000000000000000000000000000000002080000000000000000000000000000000000000001000100000001000000000000000000000000000000080000008700080000000000010000008000000001000000000000000000000082000000400080000000000000000000020000002080080000000000000001000000000001000000000000000000000000000000000208000000000000000000000000000000000001000000000000000000000000080000000000000000000080000000020008000000000000000000400088002088004100000000000000000000080020000001000000040000000420000000400080000100000000000000000000000000000000000000000000000000000000022000000000000000000000000100010000000000000000000000000000000000280000000000000001000000000001000000000000000000000000000000000208000000000000000000000000000000000001000000000000000000000000088000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000008080000100000001000000000000000000000000000000000000000000000000880041110005001000000100000004400000000100000040000004000000000000000000120000002002000000000000020000000000000002000000000000000700000000000000000000000000000000000001001200000020000012000000420000002000000000000080100000040000000001000000020000200000004000000000000000000000000000000040000000000020000000000020000000000000000120100001001200000100000002000000100000000000000000000000000000000000000000000000002000000000000000200000000000000000000000000000002000000020006022a800600000000022000000000000000000000000000040000000400000040000200000000004000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000020800000000020809000000000008040001000000000000020000000000000800020000000000000001000000010000000000000000000000000000000000000220000000000800000000000000040000000000000000020200000000000a00a00800000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002020800000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000a0000000001000080048000004405e000400000000400000000050000000000000000000000000000000000000000000000000000000000000000000000000001440000000000000000000000000000000000001000001040400000000000400400000000000000000000000000400110040000100000000000000100040000040000000000000000000000000600000000000000000040000000000000100000000000000000001000000000000000000000000000000000000000000000000400000000000000004000000000004000000000000000208000000000000000000000000000000000000000000600000000000000000000000000000000000000000000004400000000010000000040000000000000100000004000000000000000000000000000000000000000000000000000000000000000000000000000000400001000009000001000100000104040000000000020000000000000000000000000000010001000000000000000000000000000000000000000000000000400000000000000000000000000004000000000000000200000000000000000000000000000000000000000000000000000068001200060000408000000000000000000000000200080800000000020000001200006802220000120000800000000000000000000000000000000000000000800006001200008000008800a000c080100000400000000010000000000000000000008000000000a000000000000000000120020000000100000100000030000000020000000000000000000000000000000000000000000000002000000000000000200400000000000000000000100000000000000000000010400000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000001000000200000120000000000800001001400000000000000c0000000000000000000000000000000000000000000008002800004200000000000004000000000000000000000002000000000000098006000000000000000000000004000000000000000000000000000000090000000000000004000000000000000 := by decide +kernel
private theorem size30 : (block30.flatMap codes).length = 350 := by decide +kernel
def block31 : List Entry := [(566701,14,238,[7314494691468036751626]),(566687,-14,-266,[7245319401190619300110]),(566623,-7,-140,[7315310617348829970447]),(562431,14,294,[7250458782729794437391]),(560815,-14,-252,[7393132818943011144199]),(560759,-14,-266,[7393132818943011143947]),(524287,-42,-882,[7471275903057477718015,7466682231405347560447,7466680120342955269887,7462071671283807005695]),(507903,7,147,[7466682231405347445503]),(507891,14,280,[4003324040778715600734,6359877582859605744317]),(507871,-35,-735,[7466682231405347443455,7392913268735924721503,7328331650578721757887]),(473055,-63,-1323,[2463886723232078858094,4007917712914029693627,4007883935899711654590,3938742418514450270935,3864973455845027434071]),(472783,-56,-1176,[7328293651422573445790,6152349596571008451286,7311035716672353159339,3938742418514450270870]),(472543,70,1470,[6351161006500002611934,4007917712914029693115,3938742418514450270423,3990590113055735237278,3917125135905029573334])]
private theorem pass31 : block31.all (inspect words2) := by decide +kernel
private theorem bits31 : bitsOf block31 = 0x16682000080080000080800080000000000080008000000080000000000000004c0004008000000004000000000000000400000000000000000000000000000040c00040004000008000000000000000004000000000000000000000000000008000000000000000000000000000000001100000010000000010000000000000400000000000000000000000000000008000000000000000000000000000000080000004000000040100000001000000000000000000000000000000000000008000000400100000000000040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a08000002000008000c8000000000000200000000000000000000000000000042000000000000000008000000000000420000000000000000020800000000080000000000000000000000000000001000600020000000000000a000000000000000000000000000000000000010001004000000000000000002201000100000020000200200000000288000000208000000000000000000000000000000000000000000504000400000000010000000000000000000000000000000000000000000006004400040000000000002001000400060004000000000000000000000000000000000000000000000000000000000000000000000000000000000000200080000000000000000000000000008000c8800000000000000000000000000400000000040000040000000000000000008080000000000000200000000000004000000040000000040000000000000000880000002000000000000000000000000000050000000050000000000000000000000100000000100000000000008000000000000000000000000000000000000000000000a000000a00000000000000000000040004000000000000000000000000000000000000220000000000000000000000000000040004000000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000100000000000000010404000000000000040000000000000000002000000000000000000320080001000c00000000000000000000000000000000200000000002200000000080000004c00000200000002000000000000000000000000000000000000000000000001000000000000000000000000001000010000000000000000000000020000000000c00000080000004cc800000000000000020000000000040000000200000000008000000000000000000000000000000002000000000000000000000010000000100000000000000000000000320000000000010000000100000000000000000000000100000001000000000022000000000800000080000000000000000000000080000000e0800000000000000000000080000004000000000100000000000000000000000000008000000000200000000040004000000000001000000000000000000000a0000800000000000000000000000500000000000110010000000000010001000000000001100000000000008000000000000000000000000000000000000000000000880000000022000000a080808000000000a0000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000080800000000000000000000080020000000000000000004000422000a0000000004000000000504000000200010000000000010c0000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000200000002001000000020000000000002200000000000000000000000000000000010000000000000000000000000000200000000000000000000000000000000000000000000000000008000808000000000a00000080000000400000000000000000000000480000000000000000000000000000000000000200000000000000000000200100000000000008000000000000000000000000010000000000000000000000000a01080000040000000000000500000080000000000000000000000000000000000000000000000000005000440000000000000000000000000000000000000000000000008000000000300070e00000000000000000000000000000000000000000200008000000000030000c000000000000000000000000100000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000048000000404000000000000001000306000000000100000000000000000000000000000000000000000000000000000000000000000000000001080120a0000008010801000400040000000000000202000000000000a0a0000000000000000000100000001000000000400000000000000000000000031200000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000004000000000000000010004000000000001004080000000000000000000000010000000100000000000000000000000000000cc000001000000000000000000000000000000000000000000000000000000008000 := by decide +kernel
private theorem size31 : (block31.flatMap codes).length = 364 := by decide +kernel
def block32 : List Entry := [(466427,28,560,[2822733545956178085678,3917125135905029573306]),(454143,238,4998,[7402100612523368858591,6226120669578047734779,6056948574625022034942,7462879152639348000239,7471275903057477715583,7328331650578721753567,7254545800179763857903,6152351707633400629755,6078565857234442734077,1500583647622943951837,1426814685678296845278,1504907107388388232171,1353028835279338949614,7466680120342955379935,7323737978443407773247,1569758938157052808829,7392911157673532542623]),(442335,112,2352,[7328331650578721753791,6152351707633400630007,7323737978443407773023,7249952128044449877359,4971778100283706658647,1430867929208400858974,4897992249884748762983,1357082078809442963310])]
private theorem pass32 : block32.all (inspect words2) := by decide +kernel
private theorem bits32 : bitsOf block32 = 0x160000000801120000020020800104000002082000000000000080000000000106011200000000000800202800001400000000000000282000080000000000044012000800102000800000000004400000080000000080000000000000000001100104000000140000000000000000000000002800000020800880000000000400124808000400000008000000104000000000000000000000000000000000004000400000142800800080000014000000000000000000000000000000000000000080000008000000000000000880000000000000000000000000000000000000011410000000000000404000001212000000080000484800080000000000002004000000002020800000000000000000000080000000802080000000000002080060200000000800600000000060200000000000600000000000000000000080400000002000000000000000001400000000000080000000000000000106002000000000002020820000802000000000000080000000000080000000040000000000000000000000000000000000000000000000000000000000000004080080001000002000000080000000400000000000000000000000000000000800000080000000000000000000000080000000000000000000000000000000000000000102102000121200000008800000000000004080000048000880000000160000040000000000000000008000000020000000000000008000800000000106000000000000004000000000800000002000000080000000000080000000044000000004000000040000000000000000000000000000000000000000000000000220000020000000200000000000000008806000000060000000000000000040000040000000000000000000000020000000000000008000000000000000040000000000000040000000000000002000000080000000000000000000000008800000800000008000000000000000000000000000000000000000000000000000000000200080124848000080000012004800000000000000000000000000002000000000000000008000000000000000800000000000000000800000000002080000001080004000000080000000200000000000000000000800000000000080000000000000800000000000000000000000000000000000000000000000020000800000800020000000000000004000000080000000000008000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000004080006000006002080000000000000408000002080600000000000040000004000040000004000000002080000208000000000000000000000011200000000000000400000000080000000000008008000000080000000000012000004000080004000000000000000080000000000000000000000000000000000000002080800000000000800000000004800208000004800000000000000000048042080000049000000000000002080000000000080000000002000000010000000000000004000000000000000080080000000000000000000000000002000800000000000000000000000000000000000200000000000000000000000011400200000000000202090000000000000000008000000000000000000000004000000000000000000000000000000000000008000000000000000000000000060001000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000004800000080000000000000000000000084000000400000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102004080000000020000800000000004080408000002800000000000000000800004000000000000000800000002000000000000080800000000000000000000000000000000000000000000000000080008000280000000000000000000800000080000000000000000000000000000000000000000000000000000000000048006000000000000000000000000000000000000000000000000000000000800000000000008400000000000000000000000000000000000000000000002800800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000000002000000000000000080000000000400000004000000000000000000000000000000000000000000080000000000000000000000000000000200080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size32 : (block32.flatMap codes).length = 378 := by decide +kernel
def block33 : List Entry := [(440023,-56,-1120,[6359807917785623511738,7236947983829437728078,7167718861461521122862,1638594355595964009130]),(437759,-28,-588,[7328331650578721753311,1426814685678296845022]),(437747,-56,-1120,[7093949899565180601742,7310716945728786351646,7457965655045744314525,1431104368429423086236]),(437727,70,1470,[7466680120342955376863,7379367637322346743183,7392911157673532540447,7328331650578721753247,1565163155442530470620]),(422111,14,238,[6226120669578047734357]),(421375,-49,-1029,[6226120669578047734651,6056948574625021920126,6152351707633400629627,6078565857234442619261,4971778100283706542907]),(420191,35,665,[5119316024897776599651,6056948574625021919846,6359875471797213561946,6078565857234442618981]),(420079,56,1120,[6226120669578047734105,6152351707633400627546,6056948574625022034282,7471509175442405540293])]
private theorem pass33 : block33.all (inspect words2) := by decide +kernel
private theorem bits33 : bitsOf block33 = 0x20800000000000000000000000000000000000000000000000000000000000002800000000000100010000100010011000000000000000000000000000000000000000000001000100000001000000000000000000000000000000000000000028800000000001040100000000000004000000000000010400000000000000000000000000000000000000140010000400000000000000000000001400000000000000000000100000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000020000000000003200000000000000000000083000000000000000000201000000000000000000200000000006011000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000000010104000000010020000002080004000000000002000800000080020000000000001000000000220000020000000000004000000000000000000000004000000000000000010200080000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000401100000000000010004000000040000000002200000000000000000000000000000000000000000000032000000302000000000000000000100000000000001010400000000000000002020000000200000000800000000000000010010000000140000000000000000020000002200000000080000000040000000400000000000000000000004001000000100000000000000000000000000100000120000000200880000000000000000001200000000000000000000000000000000000000000000000000000001001000120148000004000002020000002000000800000080800000000000001001000000040000040000000200000000000000800000000080000006000000000020000008000060000000000200000020000010000000120108000000000000800000000400000000000000000000000000000000000000000000000002000080800000080000000000000600000006000000000000000088000000000000008800000000000000000000000000000000000000000804200000000000000440000000000000000000000000000100000000000100000000000000000000000000000000000000000000000000000000000800000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000800000000100000000000000004000000020000000000000020000000000000000000000000000000000000000000000e00000000000c0800000000000000000000000001040000000000000000000000200000000000200000000000000000000100040014000000000000000000000200000000000a0000200000000000000012000000000000020008080018002000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000001000000040001002001001040000000000000001000000000000010000000001000010000000010040010040001000000000000000000000000000000011000000000040000000040000000000000000000000001000000120001002000000000000004000000000004001040000000040000000001000000000004000000040010420080040000002000000000040004001000000000000000000040000000000000000000000000000000000000000000000040000004201000000000000040200000001000000000000000000000000000000000000000000000000000000000000000000022200a0800000000000000080000000000010800000400000000000000400000002080000000000000000000000000000001000100000000000000001428000002000200004001000004080000000100000000000400000000000002008000000000a00000000000000000000000000000000000000000000000000000006800000000000000000000005000404000000400100200080000000000000000000000480000000000000000000000000000000000000000280000000000004000000400100000000a0800088000808002000040a000000000000020000000000000000000000000000010000000000000020000000000c00000000000000040000004000c00000000000000000000000000000000000000000000100004000000004000c00000000002200000100000000001040000c0000000010000004000000000000000000000000000000000000000004000000000000000200400000000000000000000000000000000000010000000000000100048000000000000000000000010000000000000000000000004000020000000000000004800200000120000000000000000000000000000200000020000000000000004000600000000000000000000000800000080000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size33 : (block33.flatMap codes).length = 364 := by decide +kernel
def block34 : List Entry := [(412927,-7,-147,[6078565857234442617212]),(412926,7,133,[6078565857234442617180]),(409567,-21,-441,[6152351707633400629879,4971778100283706542935]),(408271,42,840,[6152351707633400627798,7466612566331365212826,6130734425023979931733]),(405223,14,266,[6152351707633400627770]),(404991,21,441,[6152351707633400629371,7466680120342955264219]),(404979,28,560,[3864973455845027316506,6152351707633400629305,6359875471797213563033]),(404959,-21,-441,[7466680120342955262171,7379367637322346743175]),(404958,14,252,[7379367637322346743174]),(403807,-7,-133,[6359875471797213560922]),(403795,-7,-112,[6359875471797213560856]),(403789,-7,-77,[6359875471797213560898]),(403663,14,238,[7181262382585789235274]),(402911,28,588,[7466680120342955376731,7392911157673532539419]),(402639,14,252,[7392911157673532538891]),(398559,-14,-266,[7384264246387911639563]),(397311,7,147,[4897992249884748645229]),(397151,14,266,[7176450215531076076077]),(397039,28,560,[7181296159583061360734,7167803304229411963213]),(396799,-14,-294,[4897992249884748759853]),(372207,56,1176,[6005284550719906202362,7388268931343374828879,7383891643609593366063,1578065972754740103914])]
private theorem pass34 : block34.all (inspect words2) := by decide +kernel
private theorem bits34 : bitsOf block34 = 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000400000004000000000000000000040000000400000000000800000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000100000000000000000440010001010010001100000000000000000001000000010000000000000000000000000000000000000000000000010000000000000000000000004000000000000000000000000012000000200000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000030a000000004001000000000000000000000000000000000000000000000000000200000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000010000000000000000002000000000000000000004000000000000001000000001000000010000000002200000000000000000005400050010000100000004011000000015000100a00000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000800000000000000000000000000000000000000000000000000000000000030000000000000000000000000000001000000000000000000000000000000000020000000000000000000000000000100000000000000000000000000000000020000000000000000040000000401100000000000000000000000000000000000000000000100000000000100010000000000000000000000000001004800000000000000200000000000002001000000000000200000000000000100000000004000000003000000010002000000002080001000010001000000014001000014d800040002000000000000000300002021000000020000000000068208000020b0000000000000000000000001000100000000000000002000000040000000140000000000000000000000000200000020000000000000202000008200000020000000000000000002000000000006020800000000000002000000000100000010000000000000000000040000000000000000000000000000440000000001000200000000000000000000000000000000000000000000000000000000000040000000000000010000000000000000000200000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000010100010000000000000000000400010001000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000010000010001000400010001000200000400104020000400000000800a28000000000000000000000001000000000000000000000000000000000000020000004000000001010000011000000000000000000081000100000000000100000000000000000000000000020000002000000000000000000000002000000000000000000400000000000000000000000000000008000000000000000000000000000000000000000060008000000000000000010000000000000000000010200010000001000000000000000000000000000000010000000010002000000000000000000000000000000001000000000000000000000000000000000000040001040000080100040000000001000000000000000000800800000000820008000010000000000000000500060010002000000000000000000000000000000000000000000101000100110000000000000000040092000001000100010000000000000000000000010000000000000000000000000000142800000000000000000000000000000000000000000000000000000000000040000000000008000c48000000000000000100000000000000000000000000000000000000000000140000040000000100040000000001000000000000000000800800000000020008000000000000000000000000000000000000000080008000000000202008081428000004000000000000000000000000000080000000000000000000200028050c0000000000000000000000000000000000000000000000280000020002000000000000004800444800000400120000014c080408506c050006000000000400020000000000000000000000010000000000000000000000800000080000000000000000000000000000000010000000000000000000000000000090000c000000001000010000001000030003001010e00000000000009000000000010000002200000000000000000000000100000000000000000000000000000001000000300000010000000000000001000000000000002000000030600000360004001032040000000000000000000000040000000000000000400000040020000800381c0000000000000000000000000000000110000000100020000000000000000100000000000c0100000001000000000000040000004c0404040000000001002800 := by decide +kernel
private theorem size34 : (block34.flatMap codes).length = 385 := by decide +kernel
def block35 : List Entry := [(368639,70,1470,[7388302708614384158575,7466648454391029401855,7172687247180854151903,5992383844470088747771,5992350067455770708734,7172417030945513885279]),(368127,-28,-588,[7388302708614384273199,5992383844470088747770]),(349439,-70,-1470,[6355267022738065408125,2827310329576783298926,7255353281535304745389,6079373338589983621605,5174693415388371436317]),(341471,-70,-1470,[6359877582859605852283,5179303975509911880475,4007917712914029692987,5992350067455770708089,7328329539516329576603]),(339439,-42,-882,[6005284550719906202330,5174659638117361992519,4007917712914029693015]),(337295,14,252,[7328329539516329574426]),(335355,-28,-560,[5992383844470088745594,5174693415388371436331]),(333055,7,147,[5174693415388371321613]),(333043,7,126,[5174693415388371321097]),(333037,7,91,[5174693415388371321349]),(316671,-28,-588,[7462071671283807109231,7245341567877610948655])]
private theorem pass35 : block35.all (inspect words2) := by decide +kernel
private theorem bits35 : bitsOf block35 = 0x1040000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000001100000040400000044000000000000000000000001000000010000000000000000000000000000000000000000000000000000000000000000000000000000010400000400000100000000000100000000000000000000000000000000000000140000000000000040000100010000000000000000000000000000000000000000000000000004000000040110000000000000010000000010000000000000000000120000000000120012000020a00000000000000000000020a0000000000000000000000001000000000001000000000000000000000000000000000228000600300000000000002000000080040000000100000000000080000006020000540000000000000000000000000040000000000000000000040000004028000000000000000000000000010000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000040000000100000000000000040040004020000000000401100000010300000400008000100000000000000000008000010000000000000000000000000000000000000000000000002000000020000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000010000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000008000000002200000000100010000000000000000000000000000000000000000000000002800000000010000000000010000000000000000000000000000000000000000208000000000010000000010000000000000011000000400000000400000000000000012000000000000002000800001810000000000000081020000008000000040000000000000000000000012000000200000000000000000000000000000000000300000000000120000810100021208000100000000000000028008002040200000000000000000000600000000008000000000000000000000208100000002000000000000000000010000000000000000811000001200000080000000400000010000000000000000000000000000000000000000000000002000000000000000000200000000000600400000208100000020000020000000000000000002000000000000000000200080000100000040000000000000000100000000002000000000000000000000000000000000000000000000080000000000080000000104000000000000000000000000010400000000000081020000000080060000000000000000000000000000000100000000000000000000000000000000000804040000000001040000000001000400000100000000000000000000040000800000000000000000000000000000000000000000080080000000000080000208010400014000000000010000000000004c0000004000800000000000800020800000000000010000000100000000000000000000000000000000000000000880080001008003000000000000004008018000040090000000004000000000000000000000000000010000000100010000000000000000000000000000000002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000000000000000000000200000000000000000000000000010000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000800000000000800000000000000000000000010000000000000000000000000000000000000000080000000000000000000000000014000000000000000480100004000000000000000000000000000000000000000000000000000200008002800000080008000140000000001000000000000000000000000000000008102800800000000020840000000000000000000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000800000000000800000000000000000000000000000000000000000000000000002800001200060000004c000000800200000000000000000800000012000040000004000000008008020000000000000000000000000000000000001000040000000000600048000000801004001208080100000000480100000200000004800004080080000100020800000000000100000001000000000000000081020000900000008000000000000001000000000000000000000000000000000000000000000000200000000000000000120000000000100000000020010000000000002000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000200000000000020000800000480028002100000000000400000000000000000000001600000000000000000000000000042000000020000000000000200100000000000040000000000000000000000012000040000040000000400000000000000028008000010000000000000004000000 := by decide +kernel
private theorem size35 : (block35.flatMap codes).length = 371 := by decide +kernel
def block36 : List Entry := [(308703,-42,-882,[7466682231405347553375,7249918350773440430415,7392913268735924716063]),(303103,-56,-1176,[7388302708614384272239,7466648454391029516415,1565165266504922647163,1647308821165909691099]),(302591,14,294,[7388302708614384272175]),(302587,-14,-280,[7388302708614384271919]),(301407,-14,-280,[7249952128044449874189]),(300959,14,280,[1565165266504922646617]),(300791,14,266,[1578133526766330266202]),(298495,-14,-294,[7388268931343374828303]),(262143,28,588,[7458305536113475013631,7384806789679392444287]),(260959,-56,-1176,[6005624431787636900830,6351500887567733311965,7458305536113475013099,5171197496453379608125]),(260603,-84,-1680,[1643240803822467237726,7458288647613865740989,6351483999068124039911,7384789901179783171421,7384806789679392443755,5171197496453379608167])]
private theorem pass36 : block36.all (inspect words2) := by decide +kernel
private theorem bits36 : bitsOf block36 = 0x116000000000000000000000000800000000000000080000000800080000000000000000801000000000000000000000000000000000000000000000000000000000000000000000081000000000000000000000000000000000000000000004000000000000001000000010000000000000000020000000020000000000000000000000000000000000000000000000000000000000000000000000000000040010000000000080000000002000000000000000000000000000000000000004001000000000000000000080020000000000000000000000000000000000000811000000400000000400000000000000000000000040000000400000000000000002001000000000081000100000000000000000000000000000000000020a000000000000000000000000100000000011600200400000000200000000000000080000000000001800600010000008000000200000000000000008000008000000000000000000000450006001000200420000000000000200100000000000000000000011600200000020800200800000000000000080000000800080000000000000000000000000000000000000004000000000000000000000000000000000000080020000000400800200100000400000000000000001000200000000000510000000000000000000000010000080100000000000000000000000000000000200000000000000000000000000000000000000000000000000000002000000000000000000001160000040000800000002000000080000000800080000000000000011600000000000000400800000002000000080000000800080000000000000000400000040000000000000000000000000000000000000000000000000000000000002000000200000000008000000000000000000000000000800000000000004000000400000000000000000000800000000020000000000000000000000000400000040000000000000000000800200000000000000000000000000000000081000008010000000000000000000000000000000000000000000020018012000000000000000000402000000000000000200000000000000000280000000000000000000000000000000000200080000000000000000000000020000000300040000000202090400100010200081000000000001010e0000002020000000000000000000000000000000000000000000000000000002000008000000000000020008002000810000000000000200040000000000010000000020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000030000002000000000000000000000000000000020000400000000000000010000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000008000801000081040000000000000000000000000000000008000000000008008000000001160000000000000040000020000000000002002000000020002000000000000040040400001000000000000000020000002004000000000000000000000000000000000008000000000200000080000000000000000000000000008000000100480000018012000000200400000000008000000200200000000008800000000040000000001000000000000000000008002000000000000000000000000001008148040004200000000101000040000000444800000400000000000000000000000000000000001040000040000000000004004000000040004000002000000000000000000000000000000000040000004000000000000000000000000000004000000000000040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000001000000000000000000000000000000000000000000000000000000008000000100000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000400000000000000000000000000000000000000000010000400000080000000000000000000000000000028000000000000000004000000400000000000008008000c002000000000000000000000000000000000000000000000000000080020000000000000000000000000010000000000000000000000000000000000000000000000000000000080008000000000000000000000000000000000002000080014000000800080000000000000800800040020000000000000004c000400140008080000000002008280000008002000000000000000000000000000000000000000000000000000280040000000000100000000000004000000800000000300000000000000040008000000000000000000100040020000002000002000400020200000020000003000000000000000000000000000000000000000000000000000000000000000000000010000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000800000000000000080000000c200000000000000000000000000000000000000000004000000000080008000000000000000000000000000000000000000000000000000800000000000000020000400000000000000000000000000000000000000800000000000000000000000 := by decide +kernel
private theorem size36 : (block36.flatMap codes).length = 350 := by decide +kernel
def block37 : List Entry := [(257535,98,2058,[7458288647613865739007,7384789901179783169887,7181587486233348754159,6005607543288027630333,7177280918832984313455,5992381733407696572154,4825304152173673926493]),(245759,-42,-882,[7458035320119726656255,7384266357450303819615,7383979252972045684591]),(237567,7,147,[7384215691679684988751]),(237563,-21,-441,[7384215691679684988239,5170606398453672267591]),(222719,28,588,[6351483999068124037757,5171180607953770333021]),(222559,28,588,[6351483999068124037241,7389380406205265428877]),(218879,98,2058,[6351500887567733310075,6350926678581018051198,5171197496453379605339,4825304152173673923435,6005050222800921643133,3990623890070053275995,3990353673834713008699]),(218367,-14,-294,[5171197496453379605323]),(218363,14,294,[6130191877625436652242])]
private theorem pass37 : block37.all (inspect words2) := by decide +kernel
private theorem bits37 : bitsOf block37 = 0x1040100040004000004000004000000000000000400000000000000000000000014001000040000004000400040000000000000000000000040000000000000044400040040000004000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000100000000000100000000000004000000000000000000000000000000004000010001000000000000000000000040000000000000000000000000000000000000001000000100000000000000011000000000000000000000000000000012002000020020002032e80020880000000020000000000020800000000000011600000000000000000020000080000000000000000000000000000000288000700040001000000000c0000000000000100000000000000006000a00600800042000000000000000008000000000000000000000000000004000800000020000100001000000000001002000000000000000000000000000008000000020800000000000000000000000000000000000000000000000000000000000000000002000010000000000028000004000800000000100000000000000000004000000000000044400040420008001000000004000000000000000000000000000000000000000000000000000000000000000003220000088000000808000000000010000010001000000000000000000000000000000008000000000000000280000100001000000000001000000000000000000000000000000008000000020800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000008800400000000000001000000000000000000008000000000000000000000000200004000000000000000000001000000000000800000000000000000000000002000000000040000000040000000000000044000000100000000100000000000000020000000010010000081000000101000208180000010000000c8000000000000000000000000000000000000000010000000000000000000008000000000000040000000000020000402080020010000008000000020000000000000020000000000000000000000700080000000000000000000000000000000000000000000200002000000000000800000002000000002000000010000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000800000000000000000000000000000000000000000000000000000000000000000000000000e08a00000000000808000000400000100000004000100000100040004000000c00200080000000002002080000400000001000000010000000000000000000000000000000000008000088000400000000004000001000000000100000000008000080000010000000000000000000000000000000000000000000000000000c000000000000000000020805e48040080028000040000008000080080008000a0800000800000000000000000400000000000000000000000010000000000008000000000000000000000088080000012000800800000000000000011000100000008000000000000000000000200010001000000010020000080000000000000008000000080008000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000004000000000000000400000000000080000000000000000000000000000000000000000000000000000008800a000c08000000000000000000400000000040000000000000000000000008000000800000000000000023000000000000000000000000000000000000000000000008000000000000000000000000000040000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000480060000000a0008000000c00000000000008000000000000000000000048000000404000000000000000000000000000000000000000006000480000000000100004000000000000000002000040000000000008002000000000000000000000000000000000200010000000000000800000010000000010008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002000000000000000200000000000000020000000000000000000000000000010000000000000000000000000000000002000000000000000002000000000000020000000000000004800280008080000000002000000800000000004000000000000000000006800000000000000000000000000000000000002000000000000000000002000000000000000000000000000000000000000000000000000000000004000000002000000000000000000000000000000 := by decide +kernel
private theorem size37 : (block37.flatMap codes).length = 350 := by decide +kernel
def block38 : List Entry := [(204795,14,294,[3990623890070053276247]),(202651,-14,-252,[7311035716672353157658]),(202495,-14,-294,[3990623890070053275739]),(202463,7,147,[3990623890070053160987]),(202462,-7,-133,[3990623890070053160985]),(200543,14,280,[5170606398453672264459]),(192735,28,532,[7384806789679392440875,7237235088821078671918]),(191999,-70,-1470,[7458288647613865738879,7384789901179783168863,7311004050720427297119,7237235088821078673775,7310716945728786352703]),(190815,42,840,[7458288647613865738333,7236694656591990047054,7384789901179783168541]),(189855,42,840,[7458288647613865738347,7310716945728786352171,7237235088821078673453]),(186619,28,560,[7384806789679392440651,7310193402512689807902]),(185597,28,532,[7384806789679392440903,7250453504799103468814]),(183551,-14,-294,[7310193402512689809439]),(183550,14,266,[7310193402512689809437]),(175615,42,882,[7383979252972045681487,7311004050720427296863,7310716945728786352671])]
private theorem pass38 : block38.all (inspect words2) := by decide +kernel
private theorem bits38 : bitsOf block38 = 0x1000000000001000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000001000000010000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004500000405000000050000044000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000800000000001000000000000000a0060002200010000000000000060002000000000000000000000000000300080000000000000000100010000000000060010000000010000000000000000000000000000000000000000000000000000000080000000000000000001000000010001000000000000000000000000000000000000000100000000000100310081000000060000000000000000000000060010000004040000000100000000000200000020000000000005000000000020000000000000000000000000000000000000000000000000000000000000000000000880000100000000000000000000000000000000000000000000000000000000800000010000000000000000000000000000000000000000000000000000000080000000000000000001000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000000000000000500000000000000040000000400000000000000000000000000200000121200000022000012000000000000000000000040800000000000000000000000200001000000000000000000000000201200000008000100000000000000510002000000360000200000000012000021060010a0000000000000000000000100040010004000010000000000000011004200000800000000200000000000002000000000120000000000000012000021000000a02800000000000100000001000000000000000000000000000000000020000008a0000100000001000000110004001100420000000200000020000022000000aa0000000000000400000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000000000040000000000040000000000000002080000000000000000000000010000000000000000000000000000000000000000000000000000000080000001000000000000000000010000000000000000080001040000000001000000000000000000000000000000000000000000000000000000000000000000000000000000030c08000000000008000104000000000000080200000000080200000000000000000000000000000000000000000000000000000000000000000000110004000100000040010005001000000400000409120208011000000a000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000200000000000000001001000200000001000000000000000000000001000000200000000000000000000000010000000000001000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002280000000104000000000100000000000000000000090404000000000004002080000000010001000000000011000000000000000000000000000000000000280040000004001000000100000000000000011000000140000004000000000000000000000000000000000000000000000000000000000000000000000000006a00000000000400000000000000000000000000000000000004000000000104802000000000000000000000000000000000000000000000000000000000000002280000000100000000000100000000000000000000010404000000000004002080000000000000000000000000000000000000480060002a800000000000002a00000000000500000400000000010404002000000040800060800016009c002020000000000000000000000000000000000000800080001600000000000000020005000004051400040110000001400000000002008800088800002800aa00000000000020000000000000200000000010000000000000001000002100000004400000000000000000000100000000000000000000000000000000002000004000000000000001000000000000000000100000001200000020000012000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000002000000000800084000000000000000c00000000000000000000000000000000008000040010000080000048006400000000000000000000000000000000000000000000000000480000000000000000000000000000400000040000000000000000000800200000000000000000000000 := by decide +kernel
private theorem size38 : (block38.flatMap codes).length = 378 := by decide +kernel
def block39 : List Entry := [(167935,7,147,[1431138145443741010523]),(167775,7,140,[7384215691679684985359]),(131071,-7,-147,[7181604374732957911935]),(129887,28,560,[1647023827750043616094,7181047054260951419229,7181334158739209668971]),(127631,-14,-266,[7181300381724891627850]),(127231,-14,-294,[7181587486233348751965]),(126463,-7,-147,[7177280918832984197743]),(126462,7,133,[7177280918832984197735]),(125355,-7,-133,[7177280918832984197161]),(125311,-35,-735,[7177280918832984310379,1647023827750043615854,7181047054260951418989,7176740486603895573035]),(125293,-7,-98,[7177280918832984195626]),(125279,14,280,[1647023827750043615822,5178960927332349347083]),(125278,-14,-252,[1647023827750043615814,5178960927332349347082]),(124415,42,882,[7181587486233348751983,7168059798544604940399,7172366365174895168047]),(124255,14,294,[7181047054260951531599]),(120063,-28,-588,[7177264030333375038031,7388787196870431294735]),(118655,28,588,[7181604374732958024287,7171825933202497947983]),(114687,21,441,[7181334158739209669247,7176740486603895573343]),(113503,-14,-280,[7181334158739209668715]),(113391,-42,-840,[7181300381724891628126,1647277155213983828061,7172417030945513883979])]
private theorem pass39 : block39.all (inspect words2) := by decide +kernel
private theorem bits39 : bitsOf block39 = 0x1000000000000000000000000000000000000000000000000000000008000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444100000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000000000080000001000100010000000100000000000000010000000000000000000000000000000000000001000000e100c4001000500000000000000000001000540010000000000001000100010000007100000010000000000000000000300070000000000000000000010000000000000000000000000000000000000000000000000800000100010001000000010000000000000000000000000000000000000000000000000000000100000000007e0030007000000000000000000000001000000000000000000000000000000020000000000404000000000000000000020000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000100000000000000000000000000000000000000000080000000000001000000000000000000000000000000000000000000000000080000010001000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000440000040400000000000000040000000000000000000000000000000020200000000000002000000000000000203200000030000013120000280000010000000100000001000000000000000000200000000000000000000088800000000000010000000000640050004000000222000000200000021000000800000100000001000000000040000000000000000000010000000000040010000000000000000000200000022200000020000000220000002000000232000008000000000000000000000000000001000000000000000000000000000200000008000000000000000000000000000000040000000000000002000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000c0000000000000000000000000000000d0404040000000005000000000000010000000000000000000000000000000000000000000000000000200000000001000000000000000000000000000000000700040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040c000000000700040000000000030e050c000000000704000000000000000000000000000000000000000000000000000000000000000000004050004004500000155400000000000000540000020400020004000000000000000000000000000000000000000000000000000000000000000000000000e880000100010000000000010000000000000000000004000000000000000000a080000100010001000000000040000000000000000000000000000000000000a8000001000100000000000000000000000000000001000000000000001000000000000000000000000000000000000000000000000000000000000000000000a88000000000000000000000000100000000000000000000000400000000010000200000000000000001000000000000001000000000000000000000000000000200044500000040000004000000000000000444000400100000010000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000400000000000000040400000000000004000080000000000000000000000000000000000000000000000000000000000000a88000000000000000000000000100000000000000000400000400000000010000200000000000000000000000000000000080008000800040000000000000008000000000000000000000000000040000048000e880280074002000e8002000000000000000000000000000000000000000000008002000e8000000000000000000004400000040000004440004001000000000a8002000a020000002000000000000000000000000000000103000000000000000300000000000001032000008a800000000000000000000000000000000000000000000000000000010000080c00000000000000000000000000000000000000020000000100000010000008c0000010000000000000000000000000000000000000000000000000000000080000000000000000000000000200000001000000000400040000000000000000000000000000000000000000000000000000000c800e000c040000004001000800000000000000000000000000000000000000000000000040000000000000000000004000000000000000000000000000000000000000080000000000000000000 := by decide +kernel
private theorem size39 : (block39.flatMap codes).length = 357 := by decide +kernel
def block40 : List Entry := [(110079,7,147,[7388263653412683745039]),(110078,-7,-133,[7388263653412683745038]),(106495,-14,-294,[7172687247180854151775])]
private theorem pass40 : block40.all (inspect words2) := by decide +kernel
private theorem bits40 : bitsOf block40 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010003000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000020200000800000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem size40 : (block40.flatMap codes).length = 28 := by decide +kernel
def blocks : List (List Entry) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40]
def entries := blocks.flatten
def table := entries.map expand
theorem first : binary 7=words2 := by decide +kernel
theorem checked : table.all (check 7 words2) := by
  apply all_pass
  simp only [entries,blocks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Bool.true_and,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,pass40]
theorem size : table.length=382 ∧ (table.flatMap keys).length=16383 := by
  rw [table,List.length_map,expanded]
  constructor
  · decide +kernel
  · simp only [entries,blocks,List.flatten_cons,List.flatten_nil,List.flatMap_append,
      List.length_append,List.flatMap_nil,List.length_nil,size0,size1,size2,size3,size4,size5,size6,size7,size8,size9,size10,size11,size12,size13,size14,size15,size16,size17,size18,size19,size20,size21,size22,size23,size24,size25,size26,size27,size28,size29,size30,size31,size32,size33,size34,size35,size36,size37,size38,size39,size40]
set_option exponentiation.threshold 20000
private theorem combine (l : List (List Entry)) (h : 1 ||| batchMask l = 2^16384-1) :
    mask (0::(l.flatten.map expand).flatMap keys) = 2^16384-1 := by
  rw [expanded,mask]
  rw [←collected] at h
  exact h
theorem complete : mask (0::table.flatMap keys)=2^16384-1 := by
  refine combine blocks ?_
  simp only [blocks,batchMask,bits0,bits1,bits2,bits3,bits4,bits5,bits6,bits7,bits8,bits9,bits10,bits11,bits12,bits13,bits14,bits15,bits16,bits17,bits18,bits19,bits20,bits21,bits22,bits23,bits24,bits25,bits26,bits27,bits28,bits29,bits30,bits31,bits32,bits33,bits34,bits35,bits36,bits37,bits38,bits39,bits40]
  decide +kernel
theorem distinct : (entries.map Prod.fst).Nodup := by decide +kernel
end SevenData
end
section
-- HeptRows
open Cuts Embeddings Strata Diagonals Sieve Batches SevenData Weights Residues GraphMass
namespace HeptRows
variable {p : Nat} [NeZero p]
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
def fingerprint (t : Graph) := mask (t.map fun d => 7*d.1 + d.2)
theorem distinct_graphs : (table.map Prod.fst).Nodup := by
  have d : ((table.map Prod.fst).map fingerprint).Nodup := by decide +kernel
  rw [List.Nodup,List.pairwise_map] at d
  exact d.imp fun a eq => a (congrArg fingerprint eq)
theorem positions :
    (List.range 16384).Perm (0::table.flatMap keys) :=
  coverage _ 16384 (by rw [List.length_cons,size.2]) complete
theorem labelled :
    ((0::table.flatMap keys).map (cuts 7)).Perm (subsets (testList 7)) := by
  rw [←CutBits.seven]
  exact positions.symm.map _
theorem representatives (hp : prime p) (odd : p%2=1) (row : Row) (m : row ∈ table) :
    realizes (Fin p) 7 row.1 (H (Fin p) 7 row.1) := by
  have ok := List.all_eq_true.mp checked _ m
  obtain ⟨E,_,f⟩ := index_odd hp odd
  rcases row with ⟨t,a,b,l⟩
  cases l with
  | nil => contradiction
  | cons u v =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,_,r,e,_⟩ := tested E f (nontrivial hp) 7 (by decide) t _ u (ok.2 u (by simp))
    change realizes (Fin p) 7 t (H (Fin p) 7 t)
    rw [e]
    exact r
theorem normalized (hp : prime p) (odd : p%2=1) :
    ∃ E : List (Mat (Fin p)), ordered E ∧
      (E.length:Int)*(((solutions p 7).filter rr).length:Int)=tabulate p 7 false table ∧
      (E.length:Int)*(((solutions (2*p) 7).filter (oc p)).length:Int)=tabulate p 7 true table := by
  exact Weights.original hp odd 7 (by decide) words2 first table checked labelled (by decide +kernel)
theorem counts (hp : prime p) (odd : p%2=1) :
    (p:Int)*((p:Int)^2-1)*(((solutions p 7).filter rr).length:Int)=2*tabulate p 7 false table ∧
    (p:Int)*((p:Int)^2-1)*(((solutions (2*p) 7).filter (oc p)).length:Int)=2*tabulate p 7 true table := by
  obtain ⟨E,h,r,o⟩ := normalized hp odd
  rw [←h.2.2,←r,←o,Int.mul_assoc,Int.mul_assoc 2 (E.length:Int)]
  exact ⟨rfl,rfl⟩
end HeptRows
end
section
-- ProductCuts
open Lean.Grind Cuts
namespace ProductCuts
scoped instance productRing {A B : Type} [CommRing A] [CommRing B] : CommRing (A × B) where
  add a b := (a.1+b.1,a.2+b.2)
  mul a b := (a.1*b.1,a.2*b.2)
  natCast := ⟨fun n => (@NatCast.natCast _ Semiring.natCast n,@NatCast.natCast _ Semiring.natCast n)⟩
  ofNat n := ⟨(OfNat.ofNat n,OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => (n • a.1,n • a.2)⟩
  npow := ⟨fun a n => (a.1^n,a.2^n)⟩
  neg a := (-a.1,-a.2)
  sub a b := (a.1-b.1,a.2-b.2)
  intCast := ⟨fun z => (@IntCast.intCast _ Ring.intCast z,@IntCast.intCast _ Ring.intCast z)⟩
  zsmul := ⟨fun i a => (i • a.1,i • a.2)⟩
  add_zero a := Prod.ext (Semiring.add_zero (α:=A) a.1) (Semiring.add_zero (α:=B) a.2)
  add_comm a b := Prod.ext (Semiring.add_comm (α:=A) a.1 b.1) (Semiring.add_comm (α:=B) a.2 b.2)
  add_assoc a b c := Prod.ext (Semiring.add_assoc (α:=A) a.1 b.1 c.1) (Semiring.add_assoc (α:=B) a.2 b.2 c.2)
  mul_assoc a b c := Prod.ext (Semiring.mul_assoc (α:=A) a.1 b.1 c.1) (Semiring.mul_assoc (α:=B) a.2 b.2 c.2)
  mul_one a := Prod.ext (Semiring.mul_one (α:=A) a.1) (Semiring.mul_one (α:=B) a.2)
  left_distrib a b c := Prod.ext (Semiring.left_distrib (α:=A) a.1 b.1 c.1) (Semiring.left_distrib (α:=B) a.2 b.2 c.2)
  zero_mul a := Prod.ext (Semiring.zero_mul (α:=A) a.1) (Semiring.zero_mul (α:=B) a.2)
  one_mul a := Prod.ext (Semiring.one_mul a.1) (Semiring.one_mul a.2)
  mul_zero a := Prod.ext (Semiring.mul_zero a.1) (Semiring.mul_zero a.2)
  right_distrib a b c := Prod.ext (Semiring.right_distrib a.1 b.1 c.1) (Semiring.right_distrib a.2 b.2 c.2)
  pow_zero a := Prod.ext (Semiring.pow_zero (α:=A) a.1) (Semiring.pow_zero (α:=B) a.2)
  pow_succ a n := Prod.ext (Semiring.pow_succ (α:=A) a.1 n) (Semiring.pow_succ (α:=B) a.2 n)
  ofNat_succ n := Prod.ext (Semiring.ofNat_succ (α:=A) n) (Semiring.ofNat_succ (α:=B) n)
  ofNat_eq_natCast n := Prod.ext (Semiring.ofNat_eq_natCast (α:=A) n) (Semiring.ofNat_eq_natCast (α:=B) n)
  nsmul_eq_natCast_mul n a := Prod.ext (Semiring.nsmul_eq_natCast_mul (α:=A) n a.1) (Semiring.nsmul_eq_natCast_mul (α:=B) n a.2)
  neg_add_cancel a := Prod.ext (Ring.neg_add_cancel (α:=A) a.1) (Ring.neg_add_cancel (α:=B) a.2)
  sub_eq_add_neg a b := Prod.ext (Ring.sub_eq_add_neg (α:=A) a.1 b.1) (Ring.sub_eq_add_neg (α:=B) a.2 b.2)
  neg_zsmul i a := Prod.ext (Ring.neg_zsmul (α:=A) i a.1) (Ring.neg_zsmul (α:=B) i a.2)
  zsmul_natCast_eq_nsmul n a := Prod.ext (Ring.zsmul_natCast_eq_nsmul (α:=A) n a.1) (Ring.zsmul_natCast_eq_nsmul (α:=B) n a.2)
  intCast_ofNat n := Prod.ext (Ring.intCast_ofNat (α:=A) n) (Ring.intCast_ofNat (α:=B) n)
  intCast_neg i := Prod.ext (Ring.intCast_neg (α:=A) i) (Ring.intCast_neg (α:=B) i)
  mul_comm a b := Prod.ext (CommSemiring.mul_comm (α:=A) a.1 b.1) (CommSemiring.mul_comm (α:=B) a.2 b.2)
variable {R : Type} [CommRing R]
def pairMat (P : Mat (Fin 2)) (Q : Mat R) : Mat (Fin 2 × R) :=
  ⟨(P.a,Q.a),(P.b,Q.b),(P.c,Q.c),(P.d,Q.d)⟩
theorem matrix (w : List (Fin 2 × R)) :
    M w=pairMat (M (w.map Prod.fst)) (M (w.map Prod.snd)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [M,ih]
    rfl
theorem pairScalar (P : Mat (Fin 2)) (Q : Mat R) (s : Fin 2 × R) :
    pairMat P Q=scalar s ↔ P=scalar s.1 ∧ Q=scalar s.2 := by
  cases P
  cases Q
  simp only [pairMat,scalar,Mat.mk.injEq,Prod.ext_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩,
    ⟨h.1.2,h.2.1.2,h.2.2.1.2,h.2.2.2.2⟩⟩,
    fun ⟨e,f⟩ => ⟨⟨e.1,f.1⟩,⟨e.2.1,f.2.1⟩,⟨e.2.2.1,f.2.2.1⟩,⟨e.2.2.2,f.2.2.2⟩⟩⟩
theorem signs (s : Fin 2 × R) :
    sign s ↔ sign s.1 ∧ sign s.2 := by
  rcases s with ⟨a,b⟩
  constructor
  · rintro (h|h)
    · rw [h]
      exact ⟨Or.inl rfl,Or.inl rfl⟩
    · rw [h]
      exact ⟨Or.inr rfl,Or.inr rfl⟩
  · change sign a ∧ sign b → _
    rintro ⟨(rfl|rfl),(rfl|rfl)⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem both (w : List (Fin 2 × R)) :
    solution w ↔ solution (w.map Prod.fst) ∧ solution (w.map Prod.snd) := by
  constructor
  · rintro ⟨s,h,e⟩
    rw [matrix,pairScalar] at e
    exact ⟨⟨s.1,(signs s).mp h |>.1,e.1⟩,⟨s.2,(signs s).mp h |>.2,e.2⟩⟩
  · rintro ⟨⟨a,ha,e⟩,⟨b,hb,f⟩⟩
    exact ⟨(a,b),(signs _).mpr ⟨ha,hb⟩,(matrix w).trans ((pairScalar _ _ _).mpr ⟨e,f⟩)⟩
theorem turns {A B : Type} (w : List A) (f : A → B) (b : Bool) (k : Nat) :
    (turn w b k).map f=turn (w.map f) b k := by
  cases b <;> simp [turn,List.map_drop,List.map_take,List.map_reverse]
theorem sync (w : List (Fin 2 × R)) (b : Bool) (k r : Nat) :
    cut w b k r ↔ cut (w.map Prod.fst) b k r ∧ cut (w.map Prod.snd) b k r := by
  unfold cut K
  rw [matrix]
  simp only [pairMat,signs,List.map_drop,turns,List.length_map]
  grind
theorem reducible_iff (w : List (Fin 2 × R)) :
    reducible w ↔ ∃ b k r, cut (w.map Prod.fst) b k r ∧ cut (w.map Prod.snd) b k r := by
  simp only [split_iff,sync]
end ProductCuts
end
section
-- FieldWords
open Lean.Grind Cuts ProductCuts
open scoped Classical
namespace FieldWords
variable {R : Type}
def words (l : List R) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => (Strata.cart l (words l n)).map (fun a => a.1::a.2)
theorem words_nd (l : List R) (h : l.Nodup) (n : Nat) : (words l n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply Strata.nodup_map _ _ (Strata.cart_nd _ _ h ih)
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    simpa using e
theorem words_mem (l : List R) (h : ∀ x, x ∈ l) (n : Nat) (w : List R) :
    w ∈ words l n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.mem_map]
    constructor
    · rintro ⟨⟨x,r⟩,m,rfl⟩
      rw [Strata.cart_mem,ih] at m
      simp [m.2]
    · cases w with
      | nil => simp
      | cons a t =>
        intro e
        exact ⟨(a,t),(Strata.cart_mem _ _ _ _).mpr ⟨h a,(ih t).mpr (by simpa using e)⟩,rfl⟩
def alphabet (l : List R) := Strata.cart (List.finRange 2) l
theorem alphabet_nd (l : List R) (h : l.Nodup) : (alphabet l).Nodup :=
  Strata.cart_nd _ _ (List.nodup_finRange _) h
theorem alphabet_full (l : List R) (h : ∀ x, x ∈ l) (a : Fin 2 × R) : a ∈ alphabet l :=
  (Strata.cart_mem _ _ _ _).mpr ⟨List.mem_finRange _,h _⟩
variable [CommRing R]
noncomputable def sol (l : List R) (n : Nat) :=
  (words l n).filter (fun w => decide (solution w))
theorem members (l : List R) (h : ∀ x, x ∈ l) (n : Nat) (w : List R) :
    w ∈ sol l n ↔ w.length=n ∧ solution w := by
  simp [sol,words_mem l h]
theorem nodup (l : List R) (h : l.Nodup) (n : Nat) :
    (sol l n).Nodup := (words_nd l h n).sublist List.filter_sublist
theorem projected (l : List R) (h : l.Nodup) (f : ∀ x, x ∈ l) (n : Nat) :
    ((sol (alphabet l) n).map List.unzip).Perm (Strata.cart (Strata.solutions 2 n) (sol l n)) := by
  have injective (a b : List (Fin 2 × R)) (e : a.unzip=b.unzip) : a=b := by
    rw [←List.zip_unzip a,e,List.zip_unzip]
  apply (List.perm_ext_iff_of_nodup
    (Strata.nodup_map _ _ (nodup _ (alphabet_nd l h) n) (fun a _ b _ => injective a b))
    (Strata.cart_nd _ _ (Strata.sol_nd _ _) (nodup l h n))).mpr
  rintro ⟨u,v⟩
  rw [List.mem_map,Strata.cart_mem,Strata.sol_mem,members l f]
  constructor
  · rintro ⟨w,m,e⟩
    obtain ⟨p,q⟩ := (members _ (alphabet_full l f) _ _).mp m
    rw [List.unzip_eq_map] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨⟨by simp [p],((both w).mp q).1⟩,by simp [p],((both w).mp q).2⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    have e := a.trans c.symm
    refine ⟨u.zip v,(members _ (alphabet_full l f) _ _).mpr ⟨by simp [a,c],?_⟩,List.unzip_zip e⟩
    rw [both,List.map_fst_zip (Nat.le_of_eq e),List.map_snd_zip (Nat.le_of_eq e.symm)]
    exact ⟨b,d⟩
noncomputable def rr (w : List R) : Bool := decide (reducible w)
noncomputable def oc (w : List (Fin 2 × R)) : Bool :=
  Strata.rr w.unzip.1 && rr w.unzip.2 && !rr w
end FieldWords
end
section
-- ProductSieve
open Lean.Grind Cuts Sieve Arcs Diagonals ProductCuts FieldWords Labelled
open scoped Classical
namespace ProductSieve
variable {R : Type} [CommRing R]
theorem common (w : List (Fin 2 × R)) (d : Nat × Nat) :
    flag w d = (flag w.unzip.1 d && flag w.unzip.2 d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,K,matrix,middle,pairMat,signs,List.unzip_eq_map,
    List.map_take,List.map_drop,Bool.and_eq_true,decide_eq_true_eq]
theorem actual (l : List R) (f : ∀ x, x ∈ l) (n : Nat) (hn : 5≤n)
    (w : List (Fin 2 × R)) (m : w ∈ sol (alphabet l) n) :
    hit (oc w) = obstruct (testList n) (flag w.unzip.1) (flag w.unzip.2) := by
  obtain ⟨len,s⟩ := (members _ (alphabet_full l f) _ _).mp m
  have a : solution w.unzip.2 := by rw [List.unzip_eq_map]; exact ((both w).mp s).2
  have L : w.unzip.2.length=n := by simp [List.unzip_eq_map,len]
  have b : Strata.rr w.unzip.1 = true := by
    apply _root_.decide_eq_true
    apply binary_reduces
    simpa [List.unzip_eq_map,len] using hn
  have eq {T : Type} [CommRing T] (v : List T) (sv : solution v) (e : v.length=n) :
      (testList n).any (flag v) = rr v := by
    apply Bool.eq_iff_iff.mpr
    simpa only [rr,decide_eq_true_eq,e] using canonical v sv
  unfold oc obstruct
  rw [b,Bool.true_and,eq _ a L,← funext (common w),eq _ s len]
noncomputable def allowed (l : List R) (n : Nat) (s : List (Nat × Nat)) :=
  total (sol l n) (fun w => hit (s.all (flag w)))
theorem ordinary (l : List R) (f : ∀ x, x ∈ l) (n : Nat) :
    (((sol l n).filter rr).length : Int) =
      total (subsets (testList n)) (fun s =>
        (if s=[] then 0 else -alt s)*allowed l n s) := by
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
  unfold allowed
  simp only [←scale]
  rw [swap]
  apply eq_total
  intro w hw
  obtain ⟨e,h⟩ := (members _ f _ _).mp hw
  have he := canonical w h
  rw [e] at he
  rw [tail _ (no_repetition n)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [rr] using he.symm
theorem product (l : List R) (h : l.Nodup) (f : ∀ x, x ∈ l) (n : Nat) (hn : 5≤n) :
    (((sol (alphabet l) n).filter oc).length : Int) =
      total (Strata.solutions 2 n) (fun u => total (sol l n) (fun v =>
        obstruct (testList n) (flag u) (flag v))) := by
  let g := fun z : List (Fin 2) × List R => obstruct (testList n) (flag z.1) (flag z.2)
  rw [mass]
  have a := Mobius.sum_congr _ _ ((projected l h f n).map g)
  change total _ _ = total _ _ at a
  have e : total (sol (alphabet l) n) (fun w => hit (oc w)) =
      total ((sol (alphabet l) n).map List.unzip) g := by
    simp only [total,List.map_map]
    congr 1
    exact List.map_congr_left (actual l f n hn)
  rw [e,a,Strata.cart,Mobius.flat_total]
  simp [total,Function.comp_def,g]
theorem obstruction (l : List R) (nd : l.Nodup) (f : ∀ x, x ∈ l) (n : Nat) (hn : 5≤n) :
    (((sol (alphabet l) n).filter oc).length : Int) =
      total (subsets (testList n)) (fun s =>
        -alt s*((Strata.solutions 2 n).length-allow 2 n s)*allowed l n s) := by
  have h := weighted (testList n) ((Strata.solutions 2 n).map flag) ((sol l n).map flag)
  have e (s : List (Nat × Nat)) :
      total ((sol l n).map flag) (fun a => hit (s.all a)) = allowed l n s := by
    simp [allowed,total,Function.comp_def]
  have b (s : List (Nat × Nat)) :
      total ((Strata.solutions 2 n).map flag) (fun a => hit (s.all a)-1) =
        allow 2 n s-(Strata.solutions 2 n).length := by
    have g := distribute ((Strata.solutions 2 n).map flag) 1 1 (fun a => hit (s.all a)) (fun _ => 1)
    rw [Farey.entries,List.length_map] at g
    simpa [allow,total,Function.comp_def] using g
  rw [product l nd f n hn]
  simp only [e,b] at h
  have k : total (Strata.solutions 2 n) (fun u => total (sol l n) (fun v =>
        obstruct (testList n) (flag u) (flag v))) =
      total ((Strata.solutions 2 n).map flag) (fun a => total ((sol l n).map flag)
        (fun b => obstruct (testList n) a b)) := by
    simp [total,Function.comp_def]
  rw [k,h]
  apply eq_total
  intro s _
  grind
end ProductSieve
end
section
-- FieldSieve
open Lean.Grind Cuts ProductCuts FieldWords ProductSieve Sieve Diagonals Labelled
open scoped Classical
namespace FieldSieve
variable {R : Type} [Field R]
def ordered (l : List R) (E : List (Mat R)) :=
  (∀ Q ∈ E, oriented Q) ∧ (∀ v w : R × R, v ≠ (0,0) → w ≠ (0,0) →
    total E (fun Q =>
      hit (decide (same v (bot Q))) * hit (decide (same (top Q) w))) =
      hit (decide (sign (cross v w)))) ∧
    2*(E.length : Int) = l.length*((l.length : Int)^2-1)
theorem edges (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) :
    ∃ E, ordered l E := by
  obtain ⟨E,he,k,b⟩ := Directed.enumeration l nd full odd
  refine ⟨E,he,?_,b⟩
  intro v w nv nw
  obtain ⟨x,rfl⟩ := Farey.frame_exists _ nv
  obtain ⟨y,rfl⟩ := Farey.frame_exists _ nw
  exact k x y
noncomputable def fixed (l : List R) (n : Nat) (s : List Anchors.D) (P : Mat R) : Int :=
  (((sol l n).map (Anchors.route P)).filter
    (fun z => s.all (fun d => decide (Anchors.edgeAt P z d)))).length
theorem fixed_count (l : List R) (full : ∀ x, x ∈ l) (n : Nat)
    (s : List Anchors.D) (a : Anchors.admissible n s)
    (P : Mat R) (h : oriented P) : fixed l n s P = allowed l n s := by
  unfold fixed
  rw [List.filter_map,List.length_map,mass]
  apply eq_total
  intro w hw
  have len := ((members _ full _ _).mp hw).1
  simp only [Function.comp_apply]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact forall_congr' fun d => forall_congr' fun hd =>
    Anchors.labelled _ h w _ (Anchors.itinerary P w) _ _ (by rw [len]; exact a d hd)
noncomputable def hom (l : List R) (E : List (Mat R)) (n : Nat) (s : List Anchors.D) :=
  total E (fixed l n s)
theorem all_edges (l : List R) (full : ∀ x, x ∈ l) (n : Nat)
    (s : List Anchors.D) (a : Anchors.admissible n s)
    (E : List (Mat R)) (h : ∀ P ∈ E, oriented P) :
    hom l E n s = (E.length : Int)*allowed l n s := by
  rw [← Farey.entries]
  exact eq_total _ _ _ fun P m => fixed_count l full n s a P (h P m)
def counts (l : List R) (E : List (Mat R)) (n : Nat) (P : Mat (Fin 2)) :=
  (E.length : Int)*(((sol l n).filter rr).length : Int) =
    total (subsets (testList n)) (fun s =>
      (if s=[] then 0 else -alt s)*hom l E n s) ∧
  (E.length : Int)*(((sol (alphabet l) n).filter oc).length : Int) =
    total (subsets (testList n)) (fun s =>
      -alt s*((Strata.solutions 2 n).length-Anchors.fixed n s P)*hom l E n s)
theorem sieve (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (n : Nat) (hn : 5≤n) (P : Mat (Fin 2)) (bp : oriented P)
    (E : List (Mat R)) (h : ∀ Q ∈ E, oriented Q) : counts l E n P := by
  unfold counts
  rw [ProductSieve.ordinary l full,ProductSieve.obstruction l nd full n hn,←scale,←scale]
  constructor
  · apply eq_total
    intro s m
    rw [all_edges l full n s (Anchors.list_valid _ _ m) E h]
    grind
  · apply eq_total
    intro s m
    rw [all_edges l full n s (Anchors.list_valid _ _ m) E h,
        Anchors.fixed_count n s (Anchors.list_valid _ _ m) P bp]
    grind
theorem normalized (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (odd : (2:R)≠0) :
    (∀ w : List (Fin 2 × R), reducible w ↔
      ∃ b k r, cut (w.map Prod.fst) b k r ∧ cut (w.map Prod.snd) b k r) ∧
    ∃ E, ordered l E ∧
      ∀ n : Nat, 5≤n → ∀ P : Mat (Fin 2), oriented P → counts l E n P := by
  obtain ⟨E,h⟩ := edges l nd full odd
  exact ⟨reducible_iff,E,h,fun n a P b => sieve l nd full n a P b E h.1⟩
end FieldSieve
end
section
-- FieldMass
open Lean.Grind Cuts Strata Sieve Labelled Embeddings Anchors WalkIndex WalkCover
open scoped Classical
namespace FieldMass
variable {R : Type} [Field R]
def frames (E : List (Mat R)) :=
  (∀ P ∈ E, oriented P) ∧
  ∀ u v : V R, u≠(0,0) → v≠(0,0) → edge u v →
    total E (fun P => hit (decide (same u (bot P))) * hit (decide (same (top P) v)))=1
noncomputable def sectionAt (L : List R) (P : Mat R) (n : Nat) (s : Graph) :=
  ((FieldWords.sol L n).filter (fun w => s.all (Arcs.flag w))).map (fun w => pos P (route P w))
theorem restrict (L : List R) (full : ∀ x, x ∈ L) (P : Mat R) (h : oriented P)
    (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s)
    (x : MapV R) (m : x ∈ sectionAt L P n s) :
    satisfies (cycle n++s) x := by
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,t⟩ := List.mem_filter.mp k
  obtain ⟨l,g⟩ := (FieldWords.members _ full _ _).mp i
  obtain ⟨c,d⟩ := graph_walk P h _ g
  rw [append_ok]
  exact ⟨cycle_ok P h _ c n (d.trans l) hn,(chord_list P _ w n (d.trans l) l h (itinerary P w) s a).mpr t⟩
theorem mass_one (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (P : Mat R) (h : oriented P) (n : Nat) (hn : 3≤n)
    (s : Graph) (a : admissible n s) (x : MapV R) (g : satisfies (cycle n++s) x) :
    total (sectionAt L P n s) (fun y => hit (decide (alike n y x))) =
    hit (decide (same (x 0) (bot P))) * hit (decide (same (top P) (x 1))) := by
  let ws := (FieldWords.sol L n).filter (fun w => s.all (Arcs.flag w))
  let q (w : List R) := decide (alike n (pos P (route P w)) x)
  have eq : total (sectionAt L P n s) (fun y => hit (decide (alike n y x))) =
      ((ws.filter q).length:Int) := by
    rw [mass]
    simp only [sectionAt,total,List.map_map,ws,q,Function.comp_def]
  rw [eq]
  by_cases m : start P x
  · obtain ⟨w,l,u,f,r,j⟩ := recover_word P h n hn s a x m g
    have e : ws.filter q=[w] := by
      have t : (ws.filter q).Nodup := ((FieldWords.nodup L nd n).filter _).filter _
      have z : (ws.filter q).Perm [w] := by
        apply (List.perm_ext_iff_of_nodup t (by simp)).mpr
        intro v
        simp only [ws,q,List.mem_filter,FieldWords.members _ full,decide_eq_true_eq,List.mem_singleton]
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
theorem realize (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (nz : (0:R)≠1) (E : List (Mat R)) (fe : frames E)
    (n : Nat) (hn : 3≤n) (s : Graph) (a : admissible n s) :
    realizes R n (cycle n++s) ((E.length:Int)*ProductSieve.allowed L n s) := by
  let xs := E.flatMap (fun P => sectionAt L P n s)
  refine ⟨xs,⟨?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨P,i,j⟩ := List.mem_flatMap.mp m
    have k := restrict L full P (fe.1 P i) n hn s a x j
    exact ⟨cycle_live nz n hn x ((append_ok _ _ _).mp k).1,k⟩
  · rintro x ⟨l,g⟩
    have e := ((border _ _).mp ((append_ok _ _ _).mp g).1).2 0 (by omega)
    rw [Mobius.flat_total,← fe.2 (x 0) (x 1) (l 0 (by omega)) (l 1 (by omega)) e]
    apply eq_total
    exact fun P i => mass_one L nd full P (fe.1 _ i) n hn s a x g
  · have t := Mobius.flat_total E (fun P => sectionAt L P n s) (fun _ => 1)
    simp only [Farey.entries,Int.mul_one,sectionAt,List.length_map] at t
    rw [ProductSieve.allowed,←mass]
    exact t
theorem index_odd (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (odd : (2:R)≠0) :
    ∃ E, FieldSieve.ordered L E ∧ frames E := by
  obtain ⟨E,h⟩ := FieldSieve.edges L nd full odd
  refine ⟨E,h,h.1,?_⟩
  intro u v nu nv e
  rw [h.2.1 u v nu nv]
  unfold edge at e
  simp [hit,e]
end FieldMass
end
section
-- FieldWeights
open Lean.Grind Cuts Strata Sieve Embeddings Diagonals Labelled Arcs Batches FieldMass
open scoped Classical ProductCuts
namespace FieldWeights
variable {R : Type} [Field R]
theorem tested (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (E : List (Mat R)) (f : frames E) (nz : (0:R)≠1)
    (n : Nat) (hn : 3≤n) (t : Graph) (r : Int) (u : Witness) (m : test n t r u) :
    let s := cuts n u.1
    s≠[] ∧ -alt s=r ∧
    realizes R n t ((E.length:Int)*ProductSieve.allowed L n s) ∧
    H R n t = (E.length:Int)*ProductSieve.allowed L n s ∧ H (Fin 2) n t=6*allow 2 n s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at m
  have z := Batches.admissible n u.1
  have a := Relabel.transport _ hn _ _ _ _ z m.2 _ (realize L nd full nz E f n hn _ z)
  have b := Relabel.transport _ hn _ _ _ _ z m.2 _ (GraphMass.realize (by decide) GraphMass.binary GraphMass.index_two n hn _ z)
  exact ⟨m.1.1,m.1.2,a,evaluate _ _ _ a,evaluate _ _ _ b⟩
noncomputable def term (L : List R) (n : Nat) (o : Bool) (s : Graph) : Int :=
  (if o then -alt s*((solutions 2 n).length-allow 2 n s)
      else if s=[] then 0 else -alt s)*ProductSieve.allowed L n s
def coeff (o : Bool) (row : Row) := if o then row.2.2.1 else row.2.1
theorem block (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (E : List (Mat R)) (f : frames E) (nz : (0:R)≠1)
    (n : Nat) (hn : 3≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (row : Row) (m : check n B row) (o : Bool) :
    total (keys row) (fun k => (E.length:Int)*term L n o (cuts n k)) =
    coeff o row * H R n row.1 := by
  rcases row with ⟨t,a,b,l⟩
  cases l with
  | nil => contradiction
  | cons u l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at m
    let s := cuts n u.1
    let r := -alt s
    let c := compatible B s
    let d := if o then r*((B.length:Int)-c) else r
    have h : H (Fin 2) n t=6*c := by
      have z := (tested L nd full E f nz n hn t _ u (m.2 _ (by simp))).2.2.2.2
      rw [compatible_exact,be] at z
      exact z
    have k : coeff o (t,a,b,u::l)=((u::l).length:Int)*d := by
      have j : a=((u::l).length:Int)*r := m.1.1
      have w : b=a*((B.length:Int)-c) := m.1.2
      cases o <;> simp only [coeff,d,Bool.false_eq_true,ite_false,ite_true] <;> grind
    have eq : total (keys (t,a,b,u::l)) (fun i => (E.length:Int)*term L n o (cuts n i)) =
        total (keys (t,a,b,u::l)) (fun _ => d*H R n t) := by
      apply eq_total
      intro i hi
      obtain ⟨v,g,rfl⟩ := List.mem_map.mp hi
      obtain ⟨ne,ar,_,y,z⟩ := tested L nd full E f nz n hn t r v (m.2 v g)
      have aa : allow 2 n (cuts n v.1)=c := by omega
      rw [term,ite_eq_right ne,ar,aa,binary_exact,be,y]
      cases o <;> simp only [d,Bool.false_eq_true,ite_false,ite_true] <;> grind
    rw [eq,Farey.entries,keys,List.length_map,k]
    exact (Int.mul_assoc _ _ _).symm
theorem empty (L : List R) (n : Nat) (o : Bool) :
    term L n o []=0 := by
  have e : allow 2 n []=((solutions 2 n).length:Int) := by
    rw [allow,←mass,List.filter_eq_self.mpr (by simp)]
  simp [term,e]
noncomputable def tabulate (R : Type) [Field R] (n : Nat) (o : Bool) (rows : List Row) :=
  total rows (fun r => coeff o r * H R n r.1)
theorem collect (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (E : List (Mat R)) (f : frames E) (nz : (0:R)≠1)
    (n : Nat) (hn : 3≤n) (o : Bool)
    (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (rows : List Row) (m : rows.all (check n B))
    (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n)))
    (v : cuts n 0=[]) :
    (E.length:Int)*total (subsets (testList n)) (term L n o)=tabulate R n o rows := by
  let F (s : Graph) := (E.length:Int)*term L n o s
  have eq := Mobius.sum_congr _ _ (u.map F)
  change total _ F=total _ F at eq
  rw [←scale]
  change total _ F = _
  rw [←eq]
  have z : F (cuts n 0)=0 := by simp [F,v,empty]
  simp only [total,List.map_cons,List.map_map,List.sum_cons,z,Int.zero_add]
  change total (rows.flatMap keys) (fun k => F (cuts n k))=_
  rw [Mobius.flat_total]
  exact eq_total _ _ _ fun r h => block L nd full E f nz n hn B be _ (List.all_eq_true.mp m r h) o
theorem original (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (odd : (2:R)≠0)
    (n : Nat) (hn : 5≤n) (B : List (List (Fin 2))) (be : Batches.binary n=B)
    (rows : List Row) (m : rows.all (check n B))
    (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n)))
    (v : cuts n 0=[]) :
    ∃ E : List (Mat R), FieldSieve.ordered L E ∧
      (E.length:Int)*(((FieldWords.sol L n).filter FieldWords.rr).length:Int)=tabulate R n false rows ∧
      (E.length:Int)*(((FieldWords.sol (FieldWords.alphabet L) n).filter FieldWords.oc).length:Int)=tabulate R n true rows := by
  obtain ⟨E,h,f⟩ := index_odd L nd full odd
  have e (o : Bool) := collect L nd full E f Field.zero_ne_one n (by omega) o B be rows m u v
  refine ⟨E,h,?_,?_⟩
  · rw [ProductSieve.ordinary L full,←e false]
    rfl
  · rw [ProductSieve.obstruction L nd full n hn,←e true]
    rfl
end FieldWeights
end
section
-- FieldFive
open Lean.Grind Cuts Sieve Arcs Diagonals Labelled ProductCuts FieldWords
open Five (Bits Chord pick a1 a2 a3 a4 a5 a6 a7 group)
open scoped Classical
namespace FieldFive
variable {R : Type} [Field R]
noncomputable def fits (q : Bits) (a b c d e : R) : Bool :=
  (!q.1 || decide (a=1 ∨ a= -1)) &&
  (!q.2.1 || decide (b=1 ∨ b= -1)) &&
  (!q.2.2.1 || decide (c=1 ∨ c= -1)) &&
  (!q.2.2.2.1 || decide (d=1 ∨ d= -1)) &&
  (!q.2.2.2.2 || decide (e=1 ∨ e= -1))
noncomputable def check (q : Bits) : List R → Bool
  | [a,b,c,d,e] => fits q a b c d e
  | _ => false
noncomputable def count (L : List R) (q : Bits) : Int :=
  ((sol L 5).filter (check q)).length
omit [Field R] in
theorem shape (w : List R) (h : w.length=5) :
    ∃ a b c d e, w=[a,b,c,d,e] := by
  match w with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h
theorem pair (a b c d e : R) (h : solution [a,b,c,d,e]) :
    sign (K [b,c]) ↔ sign e := by
  have g : solution [d,e,a,b,c] := Arcs.rotate [a,b,c] [d,e] h
  have k : K [e] = e := by rw [K,one];rfl
  rw [←k]
  exact ⟨complement [b,c] [e] d a g,complement [e] [b,c] a d h⟩
theorem flags (a b c d e : R) (h : solution [a,b,c,d,e])
    (s : List Chord) (m : s ∈ subsets (testList 5)) :
    s.all (flag [a,b,c,d,e]) = fits (pick s) a b c d e := by
  have g : solution [b,c,d,e,a] := Arcs.rotate [a] [b,c,d,e] h
  have k (x : R) : K [x]=x := by rw [K,one];rfl
  have t (l : List Chord) (f : Chord → Bool) (sub : l ⊆ testList 5) :
      l.all f = true ↔
        ((1,4) ∈ l → f (1,4)) ∧ ((0,2) ∈ l → f (0,2)) ∧
        ((1,3) ∈ l → f (1,3)) ∧ ((2,4) ∈ l → f (2,4)) ∧ ((0,3) ∈ l → f (0,3)) := by
    rw [List.all_eq_true]
    constructor
    · intro H; exact ⟨H _,H _,H _,H _,H _⟩
    · intro H x hx
      have z : x ∈ ([(0,2),(0,3),(1,3),(1,4),(2,4)] : List Chord) := sub hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl|rfl|rfl|rfl|rfl <;> exact (by solve | exact H.1 hx | exact H.2.1 hx | exact H.2.2.1 hx | exact H.2.2.2.1 hx | exact H.2.2.2.2 hx)
  apply Bool.eq_iff_iff.mpr
  rw [t _ _ ((subset_spec _ _).mp m).subset]
  simp only [flag,decide_eq_true_eq]
  change (((1,4) ∈ s → sign (K [c,d])) ∧ ((0,2) ∈ s → sign (K [b])) ∧
    ((1,3) ∈ s → sign (K [c])) ∧ ((2,4) ∈ s → sign (K [d])) ∧
    ((0,3) ∈ s → sign (K [b,c]))) ↔ _
  rw [pair _ _ _ _ _ h,pair _ _ _ _ _ g,k,k,k]
  simp [fits,pick,sign]
  grind
theorem convert (L : List R) (full : ∀ x, x ∈ L) (s : List Chord) (m : s ∈ subsets (testList 5)) :
    ProductSieve.allowed L 5 s = count L (pick s) := by
  rw [count,mass]
  apply eq_total
  intro w hw
  obtain ⟨n,h⟩ := (members _ full _ _).mp hw
  obtain ⟨a,b,c,d,e,rfl⟩ := shape w n
  exact congrArg hit (flags a b c d e h s m)
theorem cyclic (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (q : Bits) : count L (Five.turn q) = count L q := by
  have f : ((sol L 5).map Anchors.shift).Perm (sol L 5) := by
    apply (List.perm_ext_iff_of_nodup (Strata.nodup_map _ _ (nodup L nd 5)
      (fun x _ y _ e => by simpa only [Anchors.back_shift] using congrArg Anchors.unshift e))
      (nodup L nd 5)).mpr
    intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨x,m,rfl⟩
      simpa only [members _ full,Anchors.shift_len,Anchors.shift_ok] using m
    · intro h
      refine ⟨Anchors.unshift w,?_,Anchors.shift_back w⟩
      rw [←Anchors.shift_back w,members _ full,Anchors.shift_len,Anchors.shift_ok] at h
      exact (members _ full _ _).mpr h
  unfold count
  rw [←(f.filter (check (Five.turn q))).length_eq,List.filter_map,List.length_map]
  congr 2
  apply List.filter_congr
  intro w hw
  obtain ⟨a,b,c,d,e,rfl⟩ := shape w ((members _ full _ _).mp hw).1
  change fits (Five.turn q) b c d e a = fits q a b c d e
  simp only [Five.turn,fits]
  ac_rfl
theorem rows (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) :
    (((sol L 5).filter rr).length : Int) =
      5*count L a1-5*count L a2-5*count L a3+5*count L a4+5*count L a5-5*count L a6+count L a7 ∧
    (((sol (alphabet L) 5).filter oc).length : Int) =
      10*count L a1-15*count L a2-20*count L a3+20*count L a4+25*count L a5-25*count L a6+5*count L a7 := by
  obtain ⟨b,h0,h1,h2,h3,h4,h5,h6,h7⟩ := Five.binary
  constructor
  · let F := fun q (t : Int) => (if q=pick [] then 0 else -t)*count L q
    have rot : ∀ q t, F (Five.turn q) t = F q t := by
      intro q t
      have key : Five.turn q=pick [] ↔ q=pick [] := by simp [Five.turn,pick];grind
      simp only [F,cyclic L nd full, key]
    rw [ProductSieve.ordinary L full]
    refine Eq.trans (b := total (subsets (testList 5)) (fun s => F (pick s) (alt s))) ?_ ?_
    · apply eq_total
      intro s m
      have z : (subsets (testList 5)).all (fun s => decide ((pick s=pick []) ↔ s=[])) := by decide +kernel
      have u := _root_.of_decide_eq_true ((List.all_eq_true.mp z) s m)
      simp only [F,u,convert L full s m]
    · rw [group F rot]
      simp only [F,ite_true,show a1≠pick [] by decide,show a2≠pick [] by decide,
        show a3≠pick [] by decide,show a4≠pick [] by decide,show a5≠pick [] by decide,
        show a6≠pick [] by decide,show a7≠pick [] by decide,ite_false]
      grind
  · let F := fun q (t : Int) => -t*(5-Five.count 2 q)*count L q
    have rot : ∀ q t, F (Five.turn q) t = F q t := by intro q t; simp only [F,Five.cyclic,cyclic L nd full]
    rw [ProductSieve.obstruction L nd full 5 (by decide)]
    refine Eq.trans (b := total (subsets (testList 5)) (fun s => F (pick s) (alt s))) ?_ ?_
    · apply eq_total
      intro s m
      simp only [F,b,Five.convert _ s m,convert L full s m];rfl
    · rw [group F rot]
      simp only [F,h0,h1,h2,h3,h4,h5,h6,h7]
      grind
end FieldFive
end
section
-- FieldPent
open Lean.Grind Cuts Strata Sieve FieldFive FieldWords
open Five (Bits)
open scoped Classical
namespace FieldPent
variable {R : Type} [Field R]
theorem triple (a b c : R) :
    K [a,b,c] = (a*b-1)*c-a ∧
    Completion.wrap [a,b,c] =
      [K [a,b,c]*(b*c-1),a,b,c,K [a,b,c]*(a*b-1)] := by
  simp only [Completion.wrap,K,M,mul,step,scalar,List.cons_append,List.nil_append,
    List.cons.injEq]
  grind
theorem middle (a b c d e : R) :
    solution [a,b,c,d,e] ↔
      sign (K [a,b,c]) ∧ d=K [a,b,c]*(a*b-1) ∧ e=K [a,b,c]*(b*c-1) := by
  have t := (triple a b c).2
  constructor
  · intro h
    have g := Arcs.rotate [a,b,c,d] [e] h
    have u := Completion.ends [a,b,c] e d g
    rw [t] at u
    refine ⟨(cap [a,b,c]).mp ⟨e,d,g⟩,?_⟩
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at u
    grind
  · rintro ⟨h,rfl,rfl⟩
    have u := (Completion.success [a,b,c]).mpr h
    rw [t] at u
    exact Arcs.rotate [_] [a,b,c,K [a,b,c]*(a*b-1)] u
abbrev Pt (R : Type) := R × R
abbrev Param (R : Type) := R × Pt R
def word (r : Param R) : List R :=
  let (t,x,y) := r
  let u := x*y-1
  [t*u,t*u*(1+y),t*x,t*y,t*u*(1+x)]
def allowed (q : Bits) (x y : R) :=
  (x*y=0 ∨ x*y=2) ∧
  (q.2.1 → sign (1+y)) ∧ (q.2.2.1 → sign x) ∧ (q.2.2.2.1 → sign y) ∧
  (q.2.2.2.2 → sign (1+x))
theorem forward (t x y : R) (ht : sign t) (hu : x*y=0 ∨ x*y=2) :
    solution (word (t,x,y)) ∧
    K [t*(x*y-1),t*(x*y-1)*(1+y),t*x]=t := by
  let u := x*y-1
  have tu : t*t=1 := by unfold sign at ht;grind
  have uu : u*u=1 := by unfold u;grind
  have xy : x*y=1+u := by unfold u;grind
  have ab : t*u*(t*u*(1+y))-1=y := by grind
  have k : K [t*u,t*u*(1+y),t*x]=t := by
    rw [(triple _ _ _).1,ab];grind
  refine ⟨?_,k⟩
  change solution [t*u,t*u*(1+y),t*x,t*y,t*u*(1+x)]
  rw [middle,k,ab]
  refine ⟨ht,rfl,?_⟩
  grind
theorem backward (a b c d e : R) (h : solution [a,b,c,d,e]) (ha : sign a) :
    let t := K [a,b,c]
    let x := t*c
    let y := t*d
    sign t ∧ (x*y=0 ∨ x*y=2) ∧ word (t,x,y) = [a,b,c,d,e] := by
  let t := K [a,b,c]
  obtain ⟨ht,hd,he⟩ := (middle _ _ _ _ _).mp h
  change sign t at ht
  have tt : t*t=1 := by unfold sign at ht;grind
  have aa : a*a=1 := by unfold sign at ha;grind
  have y : t*d=a*b-1 := by change d=t*(a*b-1) at hd;grind
  have xy : t*c*(t*d)-1=t*a := by
    rw [y]
    have k : t=(a*b-1)*c-a := (triple _ _ _).1
    grind
  refine ⟨ht,?_,?_⟩
  · change t*c*(t*d)=0 ∨ t*c*(t*d)=2
    unfold sign at ht ha;grind
  · change word (t,t*c,t*d) = _
    simp only [word,xy,List.cons.injEq]
    change e=t*(b*c-1) at he
    grind
theorem signed_mul (t z : R) (h : sign t) : sign (t*z) ↔ sign z := by
  unfold sign at *
  grind
theorem compatible (t x y : R) (ht : sign t) (hu : x*y=0 ∨ x*y=2)
    (q : Bits) : check q (word (t,x,y)) ↔ allowed q x y := by
  have hh : sign (x*y-1) := by unfold sign;grind
  have hs : sign (t*(x*y-1)) := (signed_mul _ _ ht).mpr hh
  change fits q (t*(x*y-1)) (t*(x*y-1)*(1+y)) (t*x) (t*y) (t*(x*y-1)*(1+x)) ↔ _
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  have eq (v : R) : (v=1 ∨ v= -1) ↔ sign v := Iff.rfl
  simp only [eq]
  rw [signed_mul _ _ hs,signed_mul t x ht,signed_mul t y ht,signed_mul _ _ hs]
  simp [allowed,hs,hu]
  grind
theorem inject (t x y s z v : R)
    (ht : sign t) (hu : x*y=0 ∨ x*y=2) (hs : sign s) (hv : z*v=0 ∨ z*v=2)
    (e : word (t,x,y)=word (s,z,v)) :
    (t,x,y)=(s,z,v) := by
  have a := (forward _ _ _ ht hu).2
  have b := (forward _ _ _ hs hv).2
  have k : t=s := by
    rw [←a,←b]
    simp only [word,List.cons.injEq] at e
    rw [e.2.1,e.1,e.2.2.1]
  subst s
  simp only [word,List.cons.injEq] at e
  unfold sign at ht
  simp only [Prod.mk.injEq]
  grind
noncomputable def pts (L : List R) (q : Bits) :=
  (cart L L).filter fun z => decide (allowed q z.1 z.2)
theorem pts_spec (L : List R) (full : ∀ x, x ∈ L) (q : Bits) (x y : R) : (x,y) ∈ pts L q ↔ allowed q x y := by
  simp [pts,cart_mem,full]
theorem pts_nd (L : List R) (nd : L.Nodup) (q : Bits) : (pts L q).Nodup :=
  (cart_nd _ _ nd nd).filter _
theorem biject (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (q : Bits) (qa : q.1) (ne : (1:R) ≠ -1) :
    ((cart [1,-1] (pts L q)).map word).Perm ((sol L 5).filter (check q)) := by
  have yes (s : R) : s ∈ ([1,-1] : List R) ↔ sign s := by simp [sign]
  apply (List.perm_ext_iff_of_nodup
    (nodup_map _ _ (cart_nd _ _ (by simp [ne]) (pts_nd L nd q)) ?_)
    ((nodup L nd 5).filter _)).mpr
  · intro w
    simp only [List.mem_map,List.mem_filter,members L full]
    constructor
    · rintro ⟨⟨t,x,y⟩,k,rfl⟩
      rw [cart_mem,yes,pts_spec L full] at k
      exact ⟨⟨rfl,(forward t x y k.1 k.2.1).1⟩,(compatible t x y k.1 k.2.1 q).mpr k.2⟩
    · rintro ⟨⟨n,h⟩,f⟩
      obtain ⟨a,b,c,d,e,rfl⟩ := shape w n
      have ha : sign a := by
        simp [check,fits,qa] at f
        unfold sign;grind
      obtain ⟨ht,hu,g⟩ := backward a b c d e h ha
      refine ⟨(K [a,b,c],K [a,b,c]*c,K [a,b,c]*d),?_,g⟩
      rw [cart_mem,yes,pts_spec L full]
      exact ⟨ht,(compatible _ _ _ ht hu q).mp (by rw [g];exact f)⟩
  · rintro ⟨t,x,y⟩ a ⟨s,z,v⟩ b eq
    rw [cart_mem,yes,pts_spec L full] at a b
    exact inject _ _ _ _ _ _ a.1 a.2.1 b.1 b.2.1 eq
theorem twice (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (q : Bits) (qa : q.1) (ne : (1:R) ≠ -1) :
    count L q = 2*((pts L q).length : Int) := by
  rw [count,←(biject L nd full q qa ne).length_eq,List.length_map,cart_size]
  simp
end FieldPent
end
section
-- FieldFactors
open Lean.Grind Cuts Sieve FieldFive FieldPent ProductCuts FieldWords
open Strata (nodup_map)
open Five (Bits a1 a2 a3 a4 a5 a6 a7)
open scoped Classical
namespace FieldFactors
variable {R : Type} [Field R]
theorem distinct (two : (2:R)≠0) : (1:R)≠ -1 := by
  intro e
  apply two
  grind
theorem divide (x y a : R) (h : x≠0) :
    x*y=a ↔ y=x⁻¹*a := by
  have := Field.mul_inv_cancel h
  constructor <;> intro <;> grind
theorem split_zero (x y : R) (h : x*y=0) : x=0 ∨ y=0 := by
  by_cases e : x=0
  · exact .inl e
  · have := (divide x y 0 e).mp h
    grind
noncomputable def nz (L : List R) := L.erase 0
noncomputable def pairs (L : List R) : List (Pt R) :=
  L.map (fun y => (0,y)) ++
  (nz L).map (fun x => (x,0)) ++ (nz L).map (fun x => (x,x⁻¹*2))
theorem nz_mem (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (x : R) : x ∈ nz L ↔ x≠0 := by
  simp [nz,ok.mem_erase_iff,full]
theorem perms (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (q : Bits) (l : List (Pt R)) (nd : l.Nodup)
    (h : ∀ x y, (x,y) ∈ l ↔ allowed q x y) : (pts L q).Perm l := by
  apply (List.perm_ext_iff_of_nodup (pts_nd L ok q) nd).mpr
  rintro ⟨x,y⟩
  rw [pts_spec L full,h]
theorem pairs_nd (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) : (pairs L).Nodup := by
  have n : (nz L).Nodup := ok.erase _
  have nd (f : R → R) : ((nz L).map (fun x => (x,f x))).Nodup :=
    nodup_map _ _ n (by intro a _ b _ e; exact congrArg Prod.fst e)
  unfold pairs
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨nodup_map _ _ ok (by intro a _ b _ e; exact congrArg Prod.snd e),
    nd (fun _ => 0),?_⟩, nd (fun x => x⁻¹*2),?_⟩
  · rintro ⟨x,y⟩ a _ b rfl
    obtain ⟨u,_,s⟩ := List.mem_map.mp a
    obtain ⟨v,g,t⟩ := List.mem_map.mp b
    have j := (nz_mem L ok full v).mp g
    exact j (congrArg Prod.fst (t.trans s.symm))
  · rintro ⟨x,y⟩ a _ b rfl
    obtain ⟨v,g,t⟩ := List.mem_map.mp b
    have j := (nz_mem L ok full v).mp g
    have h := (divide v (v⁻¹*2) 2 j).mpr rfl
    rcases List.mem_append.mp a with l|r
    · obtain ⟨u,_,s⟩ := List.mem_map.mp l
      exact j (congrArg Prod.fst (t.trans s.symm))
    · obtain ⟨u,_,s⟩ := List.mem_map.mp r
      have k : v⁻¹*2=0 := congrArg Prod.snd (t.trans s.symm)
      apply two
      grind
theorem single (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) :
    count L a1 = 6*(L.length:Int)-4 := by
  have h : (pts L a1).Perm (pairs L) := by
    apply perms L ok full _ _ (pairs_nd L ok full two)
    intro x y
    simp [pairs,full,nz_mem L ok full,allowed,a1]
    by_cases e : x=0
    · simp [e];grind
    · rw [divide x y 2 e,divide x y 0 e]
      have z : x⁻¹*0=0 := by grind
      rw [z]
      constructor
      · rintro (f|⟨a,_,rfl,g⟩|⟨a,_,rfl,g⟩) <;> grind
      · rintro (f|f)
        · exact .inr (.inl ⟨x,e,rfl,f.symm⟩)
        · exact .inr (.inr ⟨x,e,rfl,f.symm⟩)
  rw [twice L ok full a1 rfl (distinct two),h.length_eq]
  simp only [pairs,nz,List.length_append,List.length_map,List.length_erase_of_mem
    (full (0:R))]
  have pos := List.length_pos_of_mem (full (0:R))
  omega
noncomputable def adj (L : List R) : List (Pt R) :=
  L.map (fun x => (x,0)) ++ [(0,-2),(-1,-2)]
theorem adjacent (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) : count L a2 = 2*(L.length:Int)+4 := by
  have h2 := two
  have h1 := Field.zero_ne_one (α:=R)
  have h : (pts L a2).Perm (adj L) := by
    apply perms L ok full
    · rw [adj,List.nodup_append]
      refine ⟨nodup_map _ _ ok (by intro a _ b _ e; exact congrArg Prod.fst e),?_,?_⟩
      · simp;grind
      · rintro ⟨x,y⟩ a b; simp at a b;grind
    · intro x y
      simp [adj,full,allowed,a2,sign]
      have u := split_zero x y
      have v : x*y=2 → y= -2 → x= -1 := by
        intro a b
        have r : (2:R)*(x+1)=0 := by grind
        have := split_zero _ _ r
        grind
      grind
  rw [twice L ok full a2 rfl (distinct two),h.length_eq]
  simp [adj];omega
theorem apart (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) : count L a3 = 8 := by
  have h2 := two
  have h1 := Field.zero_ne_one (α:=R)
  have ne := distinct two
  have h : (pts L a3).Perm [(1,0),(-1,0),(1,2),(-1,-2)] := by
    apply perms L ok full
    · simp;grind
    · intro x y
      simp [allowed,a3,sign]
      grind
  rw [twice L ok full a3 rfl ne,h.length_eq];rfl
theorem consecutive (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) : count L a4 = 6 := by
  have h2 := two
  have h1 := Field.zero_ne_one (α:=R)
  have ne := distinct two
  have h : (pts L a4).Perm [(1,0),(-1,0),(-1,-2)] := by
    apply perms L ok full
    · simp;grind
    · intro x y
      simp [allowed,a4,sign]
      have key : (2:R)≠ -2 := by
        intro eq
        have v : (2:R)*2=0 := by grind
        have := split_zero _ _ v
        grind
      have m : 1+y= -1 → y= -2 := by intro;grind
      have n : 1+y=1 → y=0 := by intro;grind
      grind
  rw [twice L ok full a4 rfl ne,h.length_eq];rfl
theorem impossible (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) (three : (3:R)≠0) (q : Bits) (a : q.1) (b : q.2.1) (d : q.2.2.2.1) :
    count L q=0 := by
  have h : (pts L q).Perm [] := by
    apply perms L ok full _ _ (by simp)
    intro x y
    simp [allowed,b,d,sign]
    have := three
    have := two
    have j := Field.zero_ne_one (α:=R)
    grind
  rw [twice L ok full q a (distinct two),h.length_eq];rfl
theorem seven (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) (three : (3:R)≠0) :
    count L a1 = 6*(L.length:Int)-4 ∧ count L a2 = 2*(L.length:Int)+4 ∧ count L a3 = 8 ∧
    count L a4 = 6 ∧ count L a5 = 0 ∧ count L a6 = 0 ∧ count L a7 = 0 :=
  ⟨single L ok full two,adjacent L ok full two,apart L ok full two,consecutive L ok full two,
   impossible L ok full two three _ rfl rfl rfl,impossible L ok full two three _ rfl rfl rfl,
   impossible L ok full two three _ rfl rfl rfl⟩
theorem pentagon (L : List R) (ok : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) (three : (3:R)≠0) :
    (((sol L 5).filter rr).length : Int) = 20*(L.length:Int)-50 ∧
    (((sol (alphabet L) 5).filter oc).length : Int) = 30*(L.length:Int)-140 := by
  obtain ⟨r,w⟩ := rows L ok full
  obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := seven L ok full two three
  omega
end FieldFactors
end
section
-- Extension
open Lean.Grind Cuts ProductCuts FieldWords FieldWeights Batches Embeddings Sieve Diagonals
namespace Extension
variable {R : Type} [Field R]
theorem representatives (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0)
    (n : Nat) (hn : 3≤n) (B : List (List (Fin 2))) (rows : List Row)
    (checked : rows.all (check n B)) (row : Row) (m : row ∈ rows) :
    realizes R n row.1 (H R n row.1) := by
  have ok := List.all_eq_true.mp checked _ m
  obtain ⟨E,_,f⟩ := FieldMass.index_odd L nd full two
  rcases row with ⟨t,a,b,l⟩
  cases l with
  | nil => contradiction
  | cons u v =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,_,r,e,_⟩ := tested L nd full E f Field.zero_ne_one n hn t _ u (ok.2 u (by simp))
    change realizes R n t (H R n t)
    rw [e]
    exact r
def rowSums (L : List R) (n : Nat) (rows : List Row) :=
  (∀ r ∈ rows, realizes R n r.1 (H R n r.1)) ∧
  (L.length:Int)*((L.length:Int)^2-1)*(((sol L n).filter rr).length:Int) =
    2*tabulate R n false rows ∧
  (L.length:Int)*((L.length:Int)^2-1)*(((sol (alphabet L) n).filter oc).length:Int) =
    2*tabulate R n true rows
theorem evaluateRows (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0)
    (n : Nat) (hn : 5≤n) (B : List (List (Fin 2))) (be : binary n=B)
    (rows : List Row) (m : rows.all (check n B))
    (u : ((0::rows.flatMap keys).map (cuts n)).Perm (subsets (testList n)))
    (v : cuts n 0=[]) : rowSums L n rows := by
  obtain ⟨E,h,r,o⟩ := FieldWeights.original L nd full two n hn B be rows m u v
  refine ⟨representatives L nd full two n (by omega) B rows m,?_⟩
  rw [←h.2.2,←r,←o,Int.mul_assoc,Int.mul_assoc 2 (E.length:Int)]
  exact ⟨rfl,rfl⟩
theorem six (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) :
    rowSums L 6 HexData.table :=
  evaluateRows L nd full two 6 (by decide) _ HexData.first _ HexData.checked
    HexRows.labelled (by decide +kernel)
theorem seven (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0) :
    rowSums L 7 SevenData.table :=
  evaluateRows L nd full two 7 (by decide) _ SevenData.first _ SevenData.checked
    HeptRows.labelled (by decide +kernel)
theorem characteristics (R : Type) [Field R] (p : Nat) [IsCharP R p] (big : 7≤p) :
    (2:R)≠0 ∧ (3:R)≠0 ∧ (5:R)≠0 ∧ ((7:R)=0 ↔ p=7) := by
  have h (x : Nat) (hx : 0<x) (b : x<p) : (OfNat.ofNat x:R)≠0 := by
    rw [Ne,IsCharP.ofNat_eq_zero_iff p,Nat.mod_eq_of_lt b]
    omega
  refine ⟨h 2 (by decide) (by omega),h 3 (by decide) (by omega),h 5 (by decide) (by omega),?_⟩
  rw [IsCharP.ofNat_eq_zero_iff p]
  change 7%p=0 ↔ p=7
  by_cases e : p=7
  · simp [e]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
theorem transfer (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (p : Nat) [IsCharP R p] (big : 7≤p) :
    ((7:R)=0 ↔ p=7) ∧
    (∀ w : List (Fin 2 × R), reducible w ↔
      ∃ b k r, cut (w.map Prod.fst) b k r ∧ cut (w.map Prod.snd) b k r) ∧
    (∃ E, FieldSieve.ordered L E ∧
      ∀ n : Nat, 5≤n → ∀ P : Mat (Fin 2), oriented P → FieldSieve.counts L E n P) ∧
    (((sol L 5).filter rr).length:Int) = 20*(L.length:Int)-50 ∧
    (((sol (alphabet L) 5).filter oc).length:Int) = 30*(L.length:Int)-140 ∧
    rowSums L 6 HexData.table ∧ rowSums L 7 SevenData.table := by
  obtain ⟨two,three,_,sevenEq⟩ := characteristics R p big
  obtain ⟨cuts,normal⟩ := FieldSieve.normalized L nd full two
  obtain ⟨a,b⟩ := FieldFactors.pentagon L nd full two three
  exact ⟨sevenEq,cuts,normal,a,b,six L nd full two,seven L nd full two⟩
end Extension
end
