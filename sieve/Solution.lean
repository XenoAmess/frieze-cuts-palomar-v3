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
