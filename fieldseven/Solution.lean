module
public import Valuations
@[expose] public section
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
section
-- Gate
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear
open scoped Classical
namespace Gate
variable {R : Type} [CommRing R]
def nonzero (x : R) (l : List P) := ∃ f ∈ l, atX x f≠0
def permits (x : R) (g : Groups) := ∀ row ∈ g, nonzero x row
def vanishing (x : R) (l : List P) := ∀ f ∈ l, atX x f=0
def test (x : R) (s : Bans.System) := vanishing x s.1 ∧ permits x s.2
theorem dedup (x : R) (l : List P) (g : Groups) :
    test x (l,g) ↔ test x (l,g.eraseDups) := by
  simp [test,permits,List.mem_eraseDups]
theorem one (x : R) (a : P) : nonzero x [a] ↔ atX x a≠0 := by
  simp [nonzero]
theorem two (x : R) (a b : P) : nonzero x [a,b] ↔ atX x a≠0 ∨ atX x b≠0 := by
  simp [nonzero]
theorem row (x : R) (g : Groups) (l : List P) :
    permits x (l::g) ↔ nonzero x l ∧ permits x g := by
  simp [permits]
theorem endRows (x : R) : permits x [] ↔ True := by simp [permits]
theorem eqn (x : R) (l : List P) (f : P) :
    vanishing x (f::l) ↔ atX x f=0 ∧ vanishing x l := by
  simp [vanishing]
theorem endEq (x : R) : vanishing x [] ↔ True := by simp [vanishing]
noncomputable def contribution (l : List R) (b : Bool) (s : Bans.System) :=
  if b then Tally.size l (fun x => test x s) else Assignments.ind (test (0:R) s)
noncomputable def evaluate (l : List R) (b : Bool) (q : List Entry) :=
  total q (fun r => contribution l b r.2)
omit [CommRing R] in
theorem tally (l : List R) (f : R → Prop) :
    total l (fun x => Assignments.ind (f x))=Tally.size l f := by
  unfold total Tally.size
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : f a <;> simp [List.filter,Assignments.ind,h] at * <;> omega
theorem allRoots (l : List R) (s : Bans.System) :
    total l (fun x => Assignments.ind (test x s))=contribution l true s :=
  tally _ _
theorem constantRoot (l : List R) (s : Bans.System) :
    total [0] (fun x : R => Assignments.ind (test x s))=contribution l false s := by
  simp [total,contribution]
def varying (d : Spec) := decide (slots (guide d)≠0)
variable {p : Nat} [NeZero p]
theorem root (d : Spec) (s : Bans.System) :
    roots p d s=contribution (List.finRange p) (varying d) s := by
  by_cases h : slots (guide d)=0
  · simp only [roots,inputs,h,ite_true,varying,ne_eq,not_true_eq_false,decide_false]
    exact constantRoot _ _
  · rw [roots,inputs,ite_eq_right h,show varying d=true by simp [varying,h]]
    exact allRoots _ _
theorem sum (d : Spec) (l : List Entry) :
    total l (fun r => roots p d r.2)=evaluate (List.finRange p) (varying d) l :=
  eq_total _ _ _ (fun r _ => root d r.2)
end Gate
end
section
-- Expanded
open Lean.Grind Polys Gate Atlas
namespace Expanded
variable {R : Type} [CommRing R]
theorem term0 (x : R) : atX x [3] = (3 : R) := by
  simp only [atX] <;> grind
theorem term1 (x : R) : atX x [1] = (1 : R) := by
  simp only [atX] <;> grind
theorem term2 (x : R) : atX x [2] = (2 : R) := by
  simp only [atX] <;> grind
theorem term3 (x : R) : atX x [] = (0 : R) := by
  simp only [atX] <;> grind
theorem term4 (x : R) : atX x [-1] = (-1 : R) := by
  simp only [atX] <;> grind
theorem term5 (x : R) : atX x [-2] = (-2 : R) := by
  simp only [atX] <;> grind
theorem term6 (x : R) : atX x [1,2,0,2,-1] = (-x^4 + 2*x^3 + 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term7 (x : R) : atX x [0,1] = (x : R) := by
  simp only [atX] <;> grind
theorem term8 (x : R) : atX x [1,1] = (x + 1 : R) := by
  simp only [atX] <;> grind
theorem term9 (x : R) : atX x [-1,1] = (x - 1 : R) := by
  simp only [atX] <;> grind
theorem term10 (x : R) : atX x [3,-1] = (3 - x : R) := by
  simp only [atX] <;> grind
theorem term11 (x : R) : atX x [0,2] = (2*x : R) := by
  simp only [atX] <;> grind
theorem term12 (x : R) : atX x [1,0,1] = (x^2 + 1 : R) := by
  simp only [atX] <;> grind
theorem term13 (x : R) : atX x [1,2,-1] = (-x^2 + 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term14 (x : R) : atX x [1,-1] = (1 - x : R) := by
  simp only [atX] <;> grind
theorem term15 (x : R) : atX x [0,-1] = (-x : R) := by
  simp only [atX] <;> grind
theorem term16 (x : R) : atX x [0,0,1] = (x^2 : R) := by
  simp only [atX] <;> grind
theorem term17 (x : R) : atX x [0,0,-1] = (-x^2 : R) := by
  simp only [atX] <;> grind
theorem term18 (x : R) : atX x [-1,3] = (3*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term19 (x : R) : atX x [0,1,1] = (x^2 + x : R) := by
  simp only [atX] <;> grind
theorem term20 (x : R) : atX x [-1,-1] = (-x - 1 : R) := by
  simp only [atX] <;> grind
theorem term21 (x : R) : atX x [0,-1,-1] = (-x^2 - x : R) := by
  simp only [atX] <;> grind
theorem term22 (x : R) : atX x [1,-2,0,-2,-1] = (-x^4 - 2*x^3 - 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term23 (x : R) : atX x [3,1] = (x + 3 : R) := by
  simp only [atX] <;> grind
theorem term24 (x : R) : atX x [-1,2,1] = (x^2 + 2*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term25 (x : R) : atX x [-1,0,-1] = (-x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term26 (x : R) : atX x [1,3] = (3*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term27 (x : R) : atX x [0,-1,1] = (x^2 - x : R) := by
  simp only [atX] <;> grind
theorem term28 (x : R) : atX x [0,1,-1] = (-x^2 + x : R) := by
  simp only [atX] <;> grind
theorem term29 (x : R) : atX x [5] = (5 : R) := by
  simp only [atX] <;> grind
theorem term30 (x : R) : atX x [-3] = (-3 : R) := by
  simp only [atX] <;> grind
theorem term31 (x : R) : atX x [-4] = (-4 : R) := by
  simp only [atX] <;> grind
theorem term32 (x : R) : atX x [4] = (4 : R) := by
  simp only [atX] <;> grind
theorem term33 (x : R) : atX x [-5] = (-5 : R) := by
  simp only [atX] <;> grind
theorem term34 (x : R) : atX x [-6] = (-6 : R) := by
  simp only [atX] <;> grind
theorem term35 (x : R) : atX x [6] = (6 : R) := by
  simp only [atX] <;> grind
theorem term36 (x : R) : atX x [4,0,-1,2,-1] = (-x^4 + 2*x^3 - x^2 + 4 : R) := by
  simp only [atX] <;> grind
theorem term37 (x : R) : atX x [2,-1] = (2 - x : R) := by
  simp only [atX] <;> grind
theorem term38 (x : R) : atX x [2,1] = (x + 2 : R) := by
  simp only [atX] <;> grind
theorem term39 (x : R) : atX x [0,0,-2] = (-2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term40 (x : R) : atX x [2,-4] = (2 - 4*x : R) := by
  simp only [atX] <;> grind
theorem term41 (x : R) : atX x [0,-2] = (-2*x : R) := by
  simp only [atX] <;> grind
theorem term42 (x : R) : atX x [4,0,-1,-2,-1] = (-x^4 - 2*x^3 - x^2 + 4 : R) := by
  simp only [atX] <;> grind
theorem term43 (x : R) : atX x [-3,-1] = (-x - 3 : R) := by
  simp only [atX] <;> grind
theorem term44 (x : R) : atX x [1,-2,-1] = (-x^2 - 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term45 (x : R) : atX x [0,0,2] = (2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term46 (x : R) : atX x [2,4] = (4*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term47 (x : R) : atX x [15] = (15 : R) := by
  simp only [atX] <;> grind
theorem term48 (x : R) : atX x [-1,0,11,-24,21,-8,1] = (x^6 - 8*x^5 + 21*x^4 - 24*x^3 + 11*x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term49 (x : R) : atX x [2,2] = (2*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term50 (x : R) : atX x [2,-2] = (2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term51 (x : R) : atX x [1,0,-1] = (1 - x^2 : R) := by
  simp only [atX] <;> grind
theorem term52 (x : R) : atX x [1,2,1] = (x^2 + 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term53 (x : R) : atX x [0,-2,-2] = (-2*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term54 (x : R) : atX x [1,-6,1] = (x^2 - 6*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term55 (x : R) : atX x [5,-2,1] = (x^2 - 2*x + 5 : R) := by
  simp only [atX] <;> grind
theorem term56 (x : R) : atX x [0,3,-1] = (-x^2 + 3*x : R) := by
  simp only [atX] <;> grind
theorem term57 (x : R) : atX x [2,1,-1] = (-x^2 + x + 2 : R) := by
  simp only [atX] <;> grind
theorem term58 (x : R) : atX x [4,-2] = (4 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term59 (x : R) : atX x [1,3,-2] = (-2*x^2 + 3*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term60 (x : R) : atX x [0,1,-2,1] = (x^3 - 2*x^2 + x : R) := by
  simp only [atX] <;> grind
theorem term61 (x : R) : atX x [1,-2,1] = (x^2 - 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term62 (x : R) : atX x [2,1,-4,1] = (x^3 - 4*x^2 + x + 2 : R) := by
  simp only [atX] <;> grind
theorem term63 (x : R) : atX x [5,-6,1] = (x^2 - 6*x + 5 : R) := by
  simp only [atX] <;> grind
theorem term64 (x : R) : atX x [-2,-3,0,1] = (x^3 - 3*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term65 (x : R) : atX x [-6,2] = (2*x - 6 : R) := by
  simp only [atX] <;> grind
theorem term66 (x : R) : atX x [0,-3,-2,1] = (x^3 - 2*x^2 - 3*x : R) := by
  simp only [atX] <;> grind
theorem term67 (x : R) : atX x [0,-6,2] = (2*x^2 - 6*x : R) := by
  simp only [atX] <;> grind
theorem term68 (x : R) : atX x [3,-12,19,-16,9,-4,1] = (x^6 - 4*x^5 + 9*x^4 - 16*x^3 + 19*x^2 - 12*x + 3 : R) := by
  simp only [atX] <;> grind
theorem term69 (x : R) : atX x [-2,1,-1] = (-x^2 + x - 2 : R) := by
  simp only [atX] <;> grind
theorem term70 (x : R) : atX x [-1,1,-2] = (-2*x^2 + x - 1 : R) := by
  simp only [atX] <;> grind
theorem term71 (x : R) : atX x [-2,1,0,1] = (x^3 + x - 2 : R) := by
  simp only [atX] <;> grind
theorem term72 (x : R) : atX x [-3,2,1] = (x^2 + 2*x - 3 : R) := by
  simp only [atX] <;> grind
theorem term73 (x : R) : atX x [0,1,2,1] = (x^3 + 2*x^2 + x : R) := by
  simp only [atX] <;> grind
theorem term74 (x : R) : atX x [-2,6] = (6*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term75 (x : R) : atX x [2,1,0,1] = (x^3 + x + 2 : R) := by
  simp only [atX] <;> grind
theorem term76 (x : R) : atX x [4,-2,2] = (2*x^2 - 2*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term77 (x : R) : atX x [3,12,19,16,9,4,1] = (x^6 + 4*x^5 + 9*x^4 + 16*x^3 + 19*x^2 + 12*x + 3 : R) := by
  simp only [atX] <;> grind
theorem term78 (x : R) : atX x [-2,2] = (2*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term79 (x : R) : atX x [-1,0,1] = (x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term80 (x : R) : atX x [-1,2,-1] = (-x^2 + 2*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term81 (x : R) : atX x [5,2,1] = (x^2 + 2*x + 5 : R) := by
  simp only [atX] <;> grind
theorem term82 (x : R) : atX x [0,-2,2] = (2*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term83 (x : R) : atX x [1,6,1] = (x^2 + 6*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term84 (x : R) : atX x [2,1,1] = (x^2 + x + 2 : R) := by
  simp only [atX] <;> grind
theorem term85 (x : R) : atX x [1,1,2] = (2*x^2 + x + 1 : R) := by
  simp only [atX] <;> grind
theorem term86 (x : R) : atX x [-3,-2,1] = (x^2 - 2*x - 3 : R) := by
  simp only [atX] <;> grind
theorem term87 (x : R) : atX x [-2,-6] = (-6*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term88 (x : R) : atX x [4,2,2] = (2*x^2 + 2*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term89 (x : R) : atX x [-1,0,11,24,21,8,1] = (x^6 + 8*x^5 + 21*x^4 + 24*x^3 + 11*x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term90 (x : R) : atX x [-2,1,1] = (x^2 + x - 2 : R) := by
  simp only [atX] <;> grind
theorem term91 (x : R) : atX x [0,3,1] = (x^2 + 3*x : R) := by
  simp only [atX] <;> grind
theorem term92 (x : R) : atX x [4,2] = (2*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term93 (x : R) : atX x [-1,3,2] = (2*x^2 + 3*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term94 (x : R) : atX x [-2,1,4,1] = (x^3 + 4*x^2 + x - 2 : R) := by
  simp only [atX] <;> grind
theorem term95 (x : R) : atX x [5,6,1] = (x^2 + 6*x + 5 : R) := by
  simp only [atX] <;> grind
theorem term96 (x : R) : atX x [2,-3,0,1] = (x^3 - 3*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term97 (x : R) : atX x [-6,-2] = (-2*x - 6 : R) := by
  simp only [atX] <;> grind
theorem term98 (x : R) : atX x [0,-3,2,1] = (x^3 + 2*x^2 - 3*x : R) := by
  simp only [atX] <;> grind
theorem term99 (x : R) : atX x [0,6,2] = (2*x^2 + 6*x : R) := by
  simp only [atX] <;> grind
theorem term100 (x : R) : atX x [3,-8,-8,32,-16] = (-16*x^4 + 32*x^3 - 8*x^2 - 8*x + 3 : R) := by
  simp only [atX] <;> grind
theorem term101 (x : R) : atX x [1,-2] = (1 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term102 (x : R) : atX x [2,-3] = (2 - 3*x : R) := by
  simp only [atX] <;> grind
theorem term103 (x : R) : atX x [1,-4] = (1 - 4*x : R) := by
  simp only [atX] <;> grind
theorem term104 (x : R) : atX x [-2,3] = (3*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term105 (x : R) : atX x [-3,4] = (4*x - 3 : R) := by
  simp only [atX] <;> grind
theorem term106 (x : R) : atX x [1,0,-2] = (1 - 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term107 (x : R) : atX x [1,-2,2] = (2*x^2 - 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term108 (x : R) : atX x [0,3] = (3*x : R) := by
  simp only [atX] <;> grind
theorem term109 (x : R) : atX x [0,-3] = (-3*x : R) := by
  simp only [atX] <;> grind
theorem term110 (x : R) : atX x [-1,-4] = (-4*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term111 (x : R) : atX x [-2,1] = (x - 2 : R) := by
  simp only [atX] <;> grind
theorem term112 (x : R) : atX x [-5,4] = (4*x - 5 : R) := by
  simp only [atX] <;> grind
theorem term113 (x : R) : atX x [1,2,-2] = (-2*x^2 + 2*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term114 (x : R) : atX x [1,0,2] = (2*x^2 + 1 : R) := by
  simp only [atX] <;> grind
theorem term115 (x : R) : atX x [4,-8] = (4 - 8*x : R) := by
  simp only [atX] <;> grind
theorem term116 (x : R) : atX x [0,2,-4] = (-4*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term117 (x : R) : atX x [0,-2,4] = (4*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term118 (x : R) : atX x [-2,4] = (4*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term119 (x : R) : atX x [3,8,-8,-32,-16] = (-16*x^4 - 32*x^3 - 8*x^2 + 8*x + 3 : R) := by
  simp only [atX] <;> grind
theorem term120 (x : R) : atX x [-1,-2] = (-2*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term121 (x : R) : atX x [-2,-3] = (-3*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term122 (x : R) : atX x [2,3] = (3*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term123 (x : R) : atX x [-3,-4] = (-4*x - 3 : R) := by
  simp only [atX] <;> grind
theorem term124 (x : R) : atX x [1,4] = (4*x + 1 : R) := by
  simp only [atX] <;> grind
theorem term125 (x : R) : atX x [-1,-2,-2] = (-2*x^2 - 2*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term126 (x : R) : atX x [-1,0,2] = (2*x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term127 (x : R) : atX x [-2,-1] = (-x - 2 : R) := by
  simp only [atX] <;> grind
theorem term128 (x : R) : atX x [-5,-4] = (-4*x - 5 : R) := by
  simp only [atX] <;> grind
theorem term129 (x : R) : atX x [-1,4] = (4*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term130 (x : R) : atX x [-1,0,-2] = (-2*x^2 - 1 : R) := by
  simp only [atX] <;> grind
theorem term131 (x : R) : atX x [-1,2,2] = (2*x^2 + 2*x - 1 : R) := by
  simp only [atX] <;> grind
theorem term132 (x : R) : atX x [-4,-8] = (-8*x - 4 : R) := by
  simp only [atX] <;> grind
theorem term133 (x : R) : atX x [0,-2,-4] = (-4*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term134 (x : R) : atX x [-2,-4] = (-4*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term135 (x : R) : atX x [0,2,4] = (4*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term136 (x : R) : atX x [-9] = (-9 : R) := by
  simp only [atX] <;> grind
theorem term137 (x : R) : atX x [9] = (9 : R) := by
  simp only [atX] <;> grind
theorem term138 (x : R) : atX x [12] = (12 : R) := by
  simp only [atX] <;> grind
theorem term139 (x : R) : atX x [8] = (8 : R) := by
  simp only [atX] <;> grind
theorem term140 (x : R) : atX x [-12] = (-12 : R) := by
  simp only [atX] <;> grind
theorem term141 (x : R) : atX x [0,0,0,8,-8,4] = (4*x^5 - 8*x^4 + 8*x^3 : R) := by
  simp only [atX] <;> grind
theorem term142 (x : R) : atX x [0,2,-1] = (-x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term143 (x : R) : atX x [0,1,-2] = (-2*x^2 + x : R) := by
  simp only [atX] <;> grind
theorem term144 (x : R) : atX x [0,0,0,1] = (x^3 : R) := by
  simp only [atX] <;> grind
theorem term145 (x : R) : atX x [0,0,-2,1] = (x^3 - 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term146 (x : R) : atX x [0,-4,1] = (x^2 - 4*x : R) := by
  simp only [atX] <;> grind
theorem term147 (x : R) : atX x [2,-1,1] = (x^2 - x + 2 : R) := by
  simp only [atX] <;> grind
theorem term148 (x : R) : atX x [-4,2] = (2*x - 4 : R) := by
  simp only [atX] <;> grind
theorem term149 (x : R) : atX x [0,2,-1,-1] = (-x^3 - x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term150 (x : R) : atX x [4,0,-1] = (4 - x^2 : R) := by
  simp only [atX] <;> grind
theorem term151 (x : R) : atX x [0,-2,1,-1] = (-x^3 + x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term152 (x : R) : atX x [-4,4,-1] = (-x^2 + 4*x - 4 : R) := by
  simp only [atX] <;> grind
theorem term153 (x : R) : atX x [0,2,-3,2] = (2*x^3 - 3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term154 (x : R) : atX x [4,-6,2] = (2*x^2 - 6*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term155 (x : R) : atX x [0,-2,3] = (3*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term156 (x : R) : atX x [0,2,-2] = (-2*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term157 (x : R) : atX x [0,1,0,-1] = (-x^3 + x : R) := by
  simp only [atX] <;> grind
theorem term158 (x : R) : atX x [0,0,-2,2] = (2*x^3 - 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term159 (x : R) : atX x [0,-4,2] = (2*x^2 - 4*x : R) := by
  simp only [atX] <;> grind
theorem term160 (x : R) : atX x [0,0,0,1,-1] = (-x^4 + x^3 : R) := by
  simp only [atX] <;> grind
theorem term161 (x : R) : atX x [0,0,3,-1] = (-x^3 + 3*x^2 : R) := by
  simp only [atX] <;> grind
theorem term162 (x : R) : atX x [0,0,2,-3,1] = (x^4 - 3*x^3 + 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term163 (x : R) : atX x [0,4,-3,1] = (x^3 - 3*x^2 + 4*x : R) := by
  simp only [atX] <;> grind
theorem term164 (x : R) : atX x [0,2,-3,0,1] = (x^4 - 3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term165 (x : R) : atX x [4,0,-3,1] = (x^3 - 3*x^2 + 4 : R) := by
  simp only [atX] <;> grind
theorem term166 (x : R) : atX x [0,2,-3,2,-1] = (-x^4 + 2*x^3 - 3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term167 (x : R) : atX x [4,-4,3,-1] = (-x^3 + 3*x^2 - 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term168 (x : R) : atX x [0,0,0,-8,-8,-4] = (-4*x^5 - 8*x^4 - 8*x^3 : R) := by
  simp only [atX] <;> grind
theorem term169 (x : R) : atX x [0,-2,-1] = (-x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term170 (x : R) : atX x [-2,-2] = (-2*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term171 (x : R) : atX x [0,-1,-2] = (-2*x^2 - x : R) := by
  simp only [atX] <;> grind
theorem term172 (x : R) : atX x [0,0,2,1] = (x^3 + 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term173 (x : R) : atX x [0,4,1] = (x^2 + 4*x : R) := by
  simp only [atX] <;> grind
theorem term174 (x : R) : atX x [-2,-1,-1] = (-x^2 - x - 2 : R) := by
  simp only [atX] <;> grind
theorem term175 (x : R) : atX x [-4,-2] = (-2*x - 4 : R) := by
  simp only [atX] <;> grind
theorem term176 (x : R) : atX x [0,-2,-1,1] = (x^3 - x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term177 (x : R) : atX x [-4,0,1] = (x^2 - 4 : R) := by
  simp only [atX] <;> grind
theorem term178 (x : R) : atX x [0,2,1,1] = (x^3 + x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term179 (x : R) : atX x [4,4,1] = (x^2 + 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term180 (x : R) : atX x [0,2,3] = (3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term181 (x : R) : atX x [0,-2,-3,-2] = (-2*x^3 - 3*x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term182 (x : R) : atX x [-4,-6,-2] = (-2*x^2 - 6*x - 4 : R) := by
  simp only [atX] <;> grind
theorem term183 (x : R) : atX x [0,-1,0,1] = (x^3 - x : R) := by
  simp only [atX] <;> grind
theorem term184 (x : R) : atX x [0,-1,-2,-1] = (-x^3 - 2*x^2 - x : R) := by
  simp only [atX] <;> grind
theorem term185 (x : R) : atX x [0,0,2,2] = (2*x^3 + 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term186 (x : R) : atX x [0,4,2] = (2*x^2 + 4*x : R) := by
  simp only [atX] <;> grind
theorem term187 (x : R) : atX x [0,0,-2,-3,-1] = (-x^4 - 3*x^3 - 2*x^2 : R) := by
  simp only [atX] <;> grind
theorem term188 (x : R) : atX x [0,-4,-3,-1] = (-x^3 - 3*x^2 - 4*x : R) := by
  simp only [atX] <;> grind
theorem term189 (x : R) : atX x [0,0,0,1,1] = (x^4 + x^3 : R) := by
  simp only [atX] <;> grind
theorem term190 (x : R) : atX x [0,0,3,1] = (x^3 + 3*x^2 : R) := by
  simp only [atX] <;> grind
theorem term191 (x : R) : atX x [0,2,3,0,-1] = (-x^4 + 3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term192 (x : R) : atX x [4,0,-3,-1] = (-x^3 - 3*x^2 + 4 : R) := by
  simp only [atX] <;> grind
theorem term193 (x : R) : atX x [0,2,3,2,1] = (x^4 + 2*x^3 + 3*x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term194 (x : R) : atX x [4,4,3,1] = (x^3 + 3*x^2 + 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term195 (x : R) : atX x [4,-4,4] = (4*x^2 - 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term196 (x : R) : atX x [0,2,-1,1] = (x^3 - x^2 + 2*x : R) := by
  simp only [atX] <;> grind
theorem term197 (x : R) : atX x [0,0,-3,1] = (x^3 - 3*x^2 : R) := by
  simp only [atX] <;> grind
theorem term198 (x : R) : atX x [2,-5,1] = (x^2 - 5*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term199 (x : R) : atX x [4,4,-4] = (-4*x^2 + 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term200 (x : R) : atX x [0,0,1,1] = (x^3 + x^2 : R) := by
  simp only [atX] <;> grind
theorem term201 (x : R) : atX x [-2,3,1] = (x^2 + 3*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term202 (x : R) : atX x [-2,-1,1] = (x^2 - x - 2 : R) := by
  simp only [atX] <;> grind
theorem term203 (x : R) : atX x [4,-4,-4] = (-4*x^2 - 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term204 (x : R) : atX x [2,-1,-1] = (-x^2 - x + 2 : R) := by
  simp only [atX] <;> grind
theorem term205 (x : R) : atX x [0,0,1,-1] = (-x^3 + x^2 : R) := by
  simp only [atX] <;> grind
theorem term206 (x : R) : atX x [2,3,-1] = (-x^2 + 3*x + 2 : R) := by
  simp only [atX] <;> grind
theorem term207 (x : R) : atX x [4,4,4] = (4*x^2 + 4*x + 4 : R) := by
  simp only [atX] <;> grind
theorem term208 (x : R) : atX x [0,0,-3,-1] = (-x^3 - 3*x^2 : R) := by
  simp only [atX] <;> grind
theorem term209 (x : R) : atX x [-2,-5,-1] = (-x^2 - 5*x - 2 : R) := by
  simp only [atX] <;> grind
theorem term210 (x : R) : atX x [0,-2,-1,-1] = (-x^3 - x^2 - 2*x : R) := by
  simp only [atX] <;> grind
theorem term211 (x : R) : atX x [7] = (7 : R) := by
  simp only [atX] <;> grind
theorem term212 (x : R) : atX x [-7] = (-7 : R) := by
  simp only [atX] <;> grind
theorem term213 (x : R) : atX x [-10] = (-10 : R) := by
  simp only [atX] <;> grind
theorem term214 (x : R) : atX x [-18] = (-18 : R) := by
  simp only [atX] <;> grind
theorem term215 (x : R) : atX x [-8] = (-8 : R) := by
  simp only [atX] <;> grind
theorem term216 (x : R) : atX x [18] = (18 : R) := by
  simp only [atX] <;> grind
theorem term217 (x : R) : atX x [24] = (24 : R) := by
  simp only [atX] <;> grind
end Expanded
end
section
-- Ledger
open Lean.Grind Sieve Polys Gate Atlas Expanded
open scoped Classical
namespace Ledger
variable {R : Type} [Field R]
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private theorem iffA_01 (x : R) :
    Gate.test x ([[3]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[2],[]],[[],[-2]]]) ↔ Exclusions.check_A_01 R := by
  rw [Gate.dedup]
  change Gate.test x ([[3]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[2],[-1]],[[],[-1]],[[1],[-2]],[[2],[]],[[],[-2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_A_01,term0,term1,term2,term3,term4,term5]
private theorem iffA_10 (x : R) :
    Gate.test x ([[3]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[2],[]],[[],[2]]]) ↔ Exclusions.check_A_10 R := by
  rw [Gate.dedup]
  change Gate.test x ([[3]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[2],[1]],[[],[1]],[[1],[2]],[[2],[]],[[],[2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_A_10,term0,term1,term2,term4,term3,term5]
private theorem valueA (l : List R) :
    Gate.evaluate l false rowA=(Exclusions.evaluated l).a := by
  simp only [Gate.evaluate,rowA,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffA_01,iffA_10,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffB_0000 (x : R) :
    Gate.test x ([[1,2,0,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[1,1]],[[],[-1,1]],[[-1,1]],[[1,1],[1,1]],[[3,-1],[1,1]],[[2],[0,2]],[[2],[2]],[[1,1],[0,2]],[[3,-1],[2]],[[1,1],[1,0,1]],[[3,-1],[1,2,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,1]],[[1,-1],[0,-1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[-1,3],[0,1,1]],[[-1,-1],[0,-1,-1]]]) ↔ Exclusions.check_B_0000 x := by
  rw [Gate.dedup]
  change Gate.test x ([[1,2,0,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[1,1]],[[],[-1,1]],[[-1,1]],[[1,1],[1,1]],[[3,-1],[1,1]],[[2],[0,2]],[[2],[2]],[[1,1],[0,2]],[[3,-1],[2]],[[1,1],[1,0,1]],[[3,-1],[1,2,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,1]],[[1,-1],[0,-1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[-1,3],[0,1,1]],[[-1,-1],[0,-1,-1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_B_0000,term6,term1,term2,term3,term7,term8,term9,term10,term11,term12,term13,term14,term15,term16,term17,term18,term19,term20,term21]
private theorem iffB_1000 (x : R) :
    Gate.test x ([[1,-2,0,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[-1,1]],[[],[1,1]],[[1,1]],[[3,1],[-1,1]],[[1,-1],[-1,1]],[[2],[0,2]],[[2],[-2]],[[3,1],[-2]],[[1,-1],[0,2]],[[3,1],[-1,2,1]],[[1,-1],[-1,0,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,-1]],[[1,-1],[0,1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[1,3],[0,-1,1]],[[1,-1],[0,1,-1]]]) ↔ Exclusions.check_B_1000 x := by
  rw [Gate.dedup]
  change Gate.test x ([[1,-2,0,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[2],[0,1]],[[],[0,1]],[[1],[1,1]],[[1],[-1,1]],[[2],[-1,1]],[[],[1,1]],[[1,1]],[[3,1],[-1,1]],[[1,-1],[-1,1]],[[2],[0,2]],[[2],[-2]],[[3,1],[-2]],[[1,-1],[0,2]],[[3,1],[-1,2,1]],[[1,-1],[-1,0,-1]],[[0,1]],[[1,1],[]],[[1,-1],[]],[[1],[0,1]],[[1],[0,-1]],[[1,1],[0,-1]],[[1,-1],[0,1]],[[1,1],[0,0,1]],[[1,-1],[0,0,-1]],[[1,3],[0,-1,1]],[[1,-1],[0,1,-1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_B_1000,term22,term1,term2,term4,term3,term5,term7,term8,term9,term23,term14,term11,term24,term25,term15,term16,term17,term26,term27,term28]
private theorem valueB (l : List R) :
    Gate.evaluate l true rowB=(Exclusions.evaluated l).b := by
  simp only [Gate.evaluate,rowB,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffB_0000,iffB_1000,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffC_0010 (x : R) :
    Gate.test x ([[5]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[2]],[[-3],[-2]],[[3],[4]],[[-1],[-4]],[[-5],[-6]],[[3],[6]]]) ↔ Exclusions.check_C_0010 R := by
  rw [Gate.dedup]
  change Gate.test x ([[5]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[2],[3]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[2]],[[-3],[]],[[-1],[2]],[[-3],[-2]],[[3],[4]],[[-1],[-4]],[[-5],[-6]],[[3],[6]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_C_0010,term29,term1,term2,term3,term4,term0,term30,term5,term31,term32,term33,term34,term35]
private theorem iffC_1100 (x : R) :
    Gate.test x ([[5]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[2]],[[1],[]],[[-3],[]],[[-1],[2]],[[-1],[-2]],[[1],[-2]],[[-3],[2]],[[-1],[4]],[[3],[-4]],[[-5],[6]],[[3],[-6]]]) ↔ Exclusions.check_C_1100 R := by
  rw [Gate.dedup]
  change Gate.test x ([[5]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-3],[3]],[[-2],[4]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[2]],[[-3],[]],[[-1],[-2]],[[-3],[2]],[[-1],[4]],[[3],[-4]],[[-5],[6]],[[3],[-6]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_C_1100,term29,term1,term2,term4,term3,term5,term0,term30,term32,term33,term31,term35,term34]
private theorem valueC (l : List R) :
    Gate.evaluate l false rowC=(Exclusions.evaluated l).c := by
  simp only [Gate.evaluate,rowC,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffC_0010,iffC_1100,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffD_0000 (x : R) :
    Gate.test x ([[4,0,-1,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]]]) ↔ Exclusions.check_D_0000 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,2,-1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_D_0000,term36,term1,term2,term3,term8,term9,term7,term15,term11,term37,term38,term28,term19,term14,term10,term13,term12,term39,term40,term41,term5]
private theorem iffD_1001 (x : R) :
    Gate.test x ([[4,0,-1,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]]]) ↔ Exclusions.check_D_1001 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,-2,-1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_D_1001,term42,term1,term2,term4,term3,term5,term8,term9,term7,term15,term11,term37,term38,term28,term19,term41,term14,term43,term12,term44,term45,term46]
private theorem valueD (l : List R) :
    Gate.evaluate l true rowD=(Exclusions.evaluated l).d := by
  simp only [Gate.evaluate,rowD,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffD_0000,iffD_1001,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffE_0000 (x : R) :
    Gate.test x ([[15]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]]]) ↔ Exclusions.check_E_0000 R := by
  rw [Gate.dedup]
  change Gate.test x ([[15]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[-1]],[[],[2]],[[1],[3]],[[2],[3]],[[-1],[1]],[[3],[3]],[[4],[2]],[[4],[3]],[[5],[3]],[[-4],[-4]],[[-2],[]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_E_0000,term47,term1,term2,term3,term0,term4,term32,term29,term31,term5]
private theorem iffE_1011 (x : R) :
    Gate.test x ([[15]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]]]) ↔ Exclusions.check_E_1011 R := by
  rw [Gate.dedup]
  change Gate.test x ([[15]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[3],[-2]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[4],[-4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_E_1011,term47,term1,term2,term4,term3,term5,term0,term30,term31,term29,term32]
private theorem valueE (l : List R) :
    Gate.evaluate l false rowE=(Exclusions.evaluated l).e := by
  simp only [Gate.evaluate,rowE,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffE_0000,iffE_1011,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffF_00000 (x : R) :
    Gate.test x ([[-1,0,11,-24,21,-8,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[0,3,-1],[3,-1]],[[2,1,-1],[3,-1]],[[1,2,-1],[2]],[[1,2,-1],[4,-2]],[[0,3,-1],[2]],[[2,1,-1],[4,-2]],[[1,1],[2]],[[1,3,-2],[4,-2]],[[0,1,-2,1],[1,-2,1]],[[2,1,-4,1],[5,-6,1]],[[-2,-3,0,1],[-6,2]],[[0,-3,-2,1],[0,-6,2]]]) ↔ Exclusions.check_F_00000 x := by
  rw [Gate.dedup]
  change Gate.test x ([[-1,0,11,-24,21,-8,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[0,3,-1],[3,-1]],[[2,1,-1],[3,-1]],[[1,2,-1],[2]],[[1,2,-1],[4,-2]],[[0,3,-1],[2]],[[2,1,-1],[4,-2]],[[1,3,-2],[4,-2]],[[0,1,-2,1],[1,-2,1]],[[2,1,-4,1],[5,-6,1]],[[-2,-3,0,1],[-6,2]],[[0,-3,-2,1],[0,-6,2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_F_00000,term48,term1,term2,term3,term8,term9,term7,term14,term11,term10,term13,term12,term20,term49,term50,term32,term51,term52,term53,term54,term55,term56,term57,term58,term59,term60,term61,term62,term63,term64,term65,term66,term67]
private theorem iffF_00001 (x : R) :
    Gate.test x ([[3,-12,19,-16,9,-4,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[-2,1,-1],[-1,-1]],[[0,-1,-1],[-1,-1]],[[-1,0,-1],[-2]],[[-1,0,-1],[0,-2]],[[-2,1,-1],[-2]],[[0,-1,-1],[0,-2]],[[-1,-1],[-2]],[[-1,1,-2],[0,-2]],[[-2,1,0,1],[-3,2,1]],[[0,1,-2,1],[1,-2,1]],[[0,1,2,1],[-2,6]],[[2,1,0,1],[4,-2,2]]]) ↔ Exclusions.check_F_00001 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,-12,19,-16,9,-4,1]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[-1,-1]],[[],[3,-1]],[[2,2],[3,-1]],[[1,1],[2,-2]],[[1,1],[4]],[[],[2,-2]],[[2,2],[4]],[[1,0,-1],[2,-2]],[[1,2,1],[4]],[[0,-2,-2],[1,-6,1]],[[2,2],[5,-2,1]],[[-1,1]],[[-2,1,-1],[-1,-1]],[[0,-1,-1],[-1,-1]],[[-1,0,-1],[-2]],[[-1,0,-1],[0,-2]],[[-2,1,-1],[-2]],[[0,-1,-1],[0,-2]],[[-1,-1],[-2]],[[-1,1,-2],[0,-2]],[[-2,1,0,1],[-3,2,1]],[[0,1,-2,1],[1,-2,1]],[[0,1,2,1],[-2,6]],[[2,1,0,1],[4,-2,2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_F_00001,term68,term1,term2,term3,term8,term9,term7,term14,term11,term10,term13,term12,term20,term49,term50,term32,term51,term52,term53,term54,term55,term69,term21,term25,term5,term41,term70,term71,term72,term60,term61,term73,term74,term75,term76]
private theorem iffF_10110 (x : R) :
    Gate.test x ([[3,12,19,16,9,4,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[0,-1,1],[-1,1]],[[2,1,1],[-1,1]],[[1,0,1],[-2]],[[1,0,1],[0,2]],[[0,-1,1],[0,2]],[[2,1,1],[-2]],[[1,-1],[-2]],[[1,1,2],[0,2]],[[0,1,2,1],[1,2,1]],[[2,1,0,1],[-3,-2,1]],[[0,1,-2,1],[-2,-6]],[[-2,1,0,1],[4,2,2]]]) ↔ Exclusions.check_F_10110 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,12,19,16,9,4,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[0,-1,1],[-1,1]],[[2,1,1],[-1,1]],[[1,0,1],[-2]],[[1,0,1],[0,2]],[[0,-1,1],[0,2]],[[2,1,1],[-2]],[[1,-1],[-2]],[[1,1,2],[0,2]],[[0,1,2,1],[1,2,1]],[[2,1,0,1],[-3,-2,1]],[[0,1,-2,1],[-2,-6]],[[-2,1,0,1],[4,2,2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_F_10110,term77,term1,term2,term4,term3,term5,term8,term9,term7,term41,term14,term43,term12,term44,term78,term23,term49,term32,term79,term80,term81,term82,term83,term20,term27,term84,term11,term85,term73,term52,term75,term86,term60,term87,term71,term88]
private theorem iffF_10111 (x : R) :
    Gate.test x ([[-1,0,11,24,21,8,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[-2,1,1],[3,1]],[[0,3,1],[3,1]],[[-1,2,1],[2]],[[-1,2,1],[4,2]],[[-2,1,1],[4,2]],[[0,3,1],[2]],[[-1,1],[2]],[[-1,3,2],[4,2]],[[-2,1,4,1],[5,6,1]],[[0,1,2,1],[1,2,1]],[[2,-3,0,1],[-6,-2]],[[0,-3,2,1],[0,6,2]]]) ↔ Exclusions.check_F_10111 x := by
  rw [Gate.dedup]
  change Gate.test x ([[-1,0,11,24,21,8,1]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[-1,1]],[[-2,2],[3,1]],[[],[3,1]],[[-1,1],[2,2]],[[-1,1],[4]],[[-2,2],[4]],[[],[2,2]],[[-1,0,1],[2,2]],[[-1,2,-1],[4]],[[-2,2],[5,2,1]],[[0,-2,2],[1,6,1]],[[-1,-1]],[[-2,1,1],[3,1]],[[0,3,1],[3,1]],[[-1,2,1],[2]],[[-1,2,1],[4,2]],[[-2,1,1],[4,2]],[[0,3,1],[2]],[[-1,3,2],[4,2]],[[-2,1,4,1],[5,6,1]],[[0,1,2,1],[1,2,1]],[[2,-3,0,1],[-6,-2]],[[0,-3,2,1],[0,6,2]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_F_10111,term89,term1,term2,term4,term3,term5,term8,term9,term7,term41,term14,term43,term12,term44,term78,term23,term49,term32,term79,term80,term81,term82,term83,term20,term90,term91,term24,term92,term93,term94,term95,term73,term52,term96,term97,term98,term99]
private theorem valueF (l : List R) :
    Gate.evaluate l true rowF=(Exclusions.evaluated l).f := by
  simp only [Gate.evaluate,rowF,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffF_00000,iffF_00001,iffF_10110,iffF_10111,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffG_00001 (x : R) :
    Gate.test x ([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[2,-4],[4,-8]],[[0,2,-4],[2,-4]]]) ↔ Exclusions.check_G_00001 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[2],[3]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[2,-4],[4,-8]],[[0,2,-4],[2,-4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_G_00001,term100,term1,term2,term3,term4,term0,term8,term9,term7,term14,term20,term30,term101,term102,term50,term11,term15,term103,term104,term105,term106,term107,term37,term108,term58,term49,term109,term110,term111,term112,term113,term114,term40,term115,term116]
private theorem iffG_00010 (x : R) :
    Gate.test x ([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[1,-2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[2,-4],[4,-8]],[[0,-2,4],[-2,4]]]) ↔ Exclusions.check_G_00010 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,-8,-8,32,-16]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[2],[3]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[1,-1],[1]],[[-1,-1],[-3]],[[1,-2]],[[2,-1],[3]],[[0,3],[3]],[[1,1],[4,-2]],[[1,1],[2,2]],[[2,-1],[4,-2]],[[0,3],[2,2]],[[0,-3],[-1,-4]],[[-2,1],[-5,4]],[[1,2,-2],[4,-2]],[[1,0,2],[2,2]],[[2,-3],[1]],[[0,1],[1]],[[1,-1],[2,-2]],[[1,-1],[0,2]],[[2,-3],[2,-2]],[[0,1],[0,2]],[[0,-1],[1,-4]],[[-2,3],[-3,4]],[[1,0,-2],[2,-2]],[[1,-2,2],[0,2]],[[2,-4],[4,-8]],[[0,-2,4],[-2,4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_G_00010,term100,term1,term2,term3,term4,term0,term8,term9,term7,term14,term20,term30,term101,term37,term108,term58,term49,term109,term110,term111,term112,term113,term114,term102,term50,term11,term15,term103,term104,term105,term106,term107,term40,term115,term117,term118]
private theorem iffG_11001 (x : R) :
    Gate.test x ([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[2,4],[-4,-8]],[[0,-2,-4],[-2,-4]]]) ↔ Exclusions.check_G_11001 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[2,4],[-4,-8]],[[0,-2,-4],[-2,-4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_G_11001,term119,term1,term2,term4,term3,term5,term0,term8,term9,term7,term20,term14,term30,term120,term121,term41,term49,term122,term123,term15,term124,term125,term126,term127,term108,term50,term92,term38,term128,term109,term129,term130,term131,term46,term132,term133,term134]
private theorem iffG_11010 (x : R) :
    Gate.test x ([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[-1,-2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[2,4],[-4,-8]],[[0,2,4],[2,4]]]) ↔ Exclusions.check_G_11010 x := by
  rw [Gate.dedup]
  change Gate.test x ([[3,8,-8,-32,-16]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[-1,-1],[1]],[[1,-1],[-3]],[[-1,-2]],[[-2,-1],[3]],[[0,3],[3]],[[-1,1],[2,-2]],[[-1,1],[4,2]],[[-2,-1],[4,2]],[[0,3],[2,-2]],[[2,1],[-5,-4]],[[0,-3],[-1,4]],[[-1,0,-2],[2,-2]],[[-1,2,2],[4,2]],[[-2,-3],[1]],[[0,1],[1]],[[-1,-1],[0,-2]],[[-1,-1],[2,2]],[[-2,-3],[2,2]],[[0,1],[0,-2]],[[2,3],[-3,-4]],[[0,-1],[1,4]],[[-1,-2,-2],[0,-2]],[[-1,0,2],[2,2]],[[2,4],[-4,-8]],[[0,2,4],[2,4]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_G_11010,term119,term1,term2,term4,term3,term5,term0,term8,term9,term7,term20,term14,term30,term120,term127,term108,term50,term92,term38,term128,term109,term129,term130,term131,term121,term41,term49,term122,term123,term15,term124,term125,term126,term46,term132,term135]
private theorem valueG (l : List R) :
    Gate.evaluate l true rowG=(Exclusions.evaluated l).g := by
  simp only [Gate.evaluate,rowG,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffG_00001,iffG_00010,iffG_11001,iffG_11010,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffH_00101 (x : R) :
    Gate.test x ([[-9]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1]],[[-2],[-3]],[[],[-3]],[[-1],[-4]],[[-1],[-2]],[[-2],[-4]],[[],[-2]],[[],[1]],[[2],[5]],[[-3]],[[-5],[-3]],[[1],[-3]],[[-2],[-6]],[[-2],[]],[[-5],[-6]],[[1],[]],[[-1],[-3]],[[5],[9]],[[5],[12]],[[-1],[-6]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[1],[]],[[3],[6]],[[4],[6]],[[8],[12]]]) ↔ Exclusions.check_H_00101 R := by
  rw [Gate.dedup]
  change Gate.test x ([[-9]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[2],[3]],[[-2],[-3]],[[],[-3]],[[-1],[-4]],[[-1],[-2]],[[-2],[-4]],[[],[-2]],[[2],[5]],[[-3]],[[-5],[-3]],[[1],[-3]],[[-2],[-6]],[[-2],[]],[[-5],[-6]],[[-1],[-3]],[[5],[9]],[[5],[12]],[[-1],[-6]],[[-3],[-3]],[[-2],[-2]],[[-3],[-4]],[[3],[5]],[[3],[6]],[[4],[6]],[[8],[12]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_H_00101,term136,term1,term2,term3,term4,term0,term5,term30,term31,term29,term33,term34,term137,term138,term35,term32,term139]
private theorem iffH_11100 (x : R) :
    Gate.test x ([[-9]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[2],[-3]],[[],[-3]],[[1],[-2]],[[1],[-4]],[[2],[-4]],[[],[-2]],[[-2],[5]],[[],[1]],[[-3]],[[-1],[-3]],[[5],[-3]],[[2],[-6]],[[2],[]],[[-1],[]],[[5],[-6]],[[1],[-3]],[[-5],[9]],[[-1],[6]],[[5],[-12]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[-1],[]],[[-3],[6]],[[8],[-12]],[[4],[-6]]]) ↔ Exclusions.check_H_11100 R := by
  rw [Gate.dedup]
  change Gate.test x ([[-9]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[2],[-3]],[[],[-3]],[[1],[-4]],[[2],[-4]],[[],[-2]],[[-2],[5]],[[-3]],[[-1],[-3]],[[5],[-3]],[[2],[-6]],[[2],[]],[[-1],[]],[[5],[-6]],[[1],[-3]],[[-5],[9]],[[-1],[6]],[[5],[-12]],[[-3],[3]],[[-2],[4]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[-3],[6]],[[8],[-12]],[[4],[-6]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_H_11100,term136,term1,term2,term4,term3,term5,term0,term30,term31,term29,term34,term33,term137,term35,term140,term32,term139]
private theorem valueH (l : List R) :
    Gate.evaluate l false rowH=(Exclusions.evaluated l).h := by
  simp only [Gate.evaluate,rowH,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffH_00101,iffH_11100,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffI_00010 (x : R) :
    Gate.test x ([[0,0,0,8,-8,4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[2,-1]],[[2,-1,1],[-2,1]],[[-2,1,1],[-2,1]],[[0,0,1],[]],[[0,0,1],[-4,2]],[[0,2],[]],[[0,-2,2],[-4,2]],[[0,2,-1,-1],[4,0,-1]],[[0,-2,1,-1],[-4,4,-1]],[[0,2,-3,2],[4,-6,2]],[[0,-2,3],[-4,2]],[[0,-1,1]],[[],[2]],[[0,2,-2],[2]],[[0,1,-1],[2,-1,1]],[[0,1,-1],[2,1,-1]],[[0,1,-2,1],[2,-1,1]],[[0,1,0,-1],[2,1,-1]],[[0,0,-2,2],[0,-4,2]],[[],[0,0,-2]],[[0,0,0,1,-1],[0,0,3,-1]],[[0,0,2,-3,1],[0,4,-3,1]],[[0,2,-3,0,1],[4,0,-3,1]],[[0,2,-3,2,-1],[4,-4,3,-1]]]) ↔ Exclusions.check_I_00010 x := by
  rw [Gate.dedup]
  change Gate.test x ([[0,0,0,8,-8,4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[2,-1]],[[2,-1,1],[-2,1]],[[-2,1,1],[-2,1]],[[0,0,1],[]],[[0,0,1],[-4,2]],[[0,2],[]],[[0,-2,2],[-4,2]],[[0,2,-1,-1],[4,0,-1]],[[0,-2,1,-1],[-4,4,-1]],[[0,2,-3,2],[4,-6,2]],[[0,-2,3],[-4,2]],[[0,-1,1]],[[0,2,-2],[2]],[[0,1,-1],[2,-1,1]],[[0,1,-1],[2,1,-1]],[[0,1,-2,1],[2,-1,1]],[[0,1,0,-1],[2,1,-1]],[[0,0,-2,2],[0,-4,2]],[[],[0,0,-2]],[[0,0,0,1,-1],[0,0,3,-1]],[[0,0,2,-3,1],[0,4,-3,1]],[[0,2,-3,0,1],[4,0,-3,1]],[[0,2,-3,2,-1],[4,-4,3,-1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_I_00010,term141,term1,term8,term9,term7,term2,term3,term15,term11,term37,term38,term28,term19,term142,term17,term50,term143,term144,term16,term145,term146,term147,term111,term90,term148,term82,term149,term150,term151,term152,term153,term154,term155,term27,term156,term57,term60,term157,term158,term159,term39,term160,term161,term162,term163,term164,term165,term166,term167]
private theorem iffI_00100 (x : R) :
    Gate.test x ([[0,0,0,-8,-8,-4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[-2,-1]],[[-2,-1,-1],[-2,-1]],[[2,1,-1],[-2,-1]],[[0,0,-1],[-4,-2]],[[0,0,-1],[]],[[0,-2,-2],[-4,-2]],[[0,2],[]],[[0,-2,-1,1],[-4,0,1]],[[0,2,1,1],[4,4,1]],[[0,2,3],[4,2]],[[0,-2,-3,-2],[-4,-6,-2]],[[0,1,1]],[[],[-2]],[[0,-2,-2],[-2]],[[0,-1,-1],[-2,1,1]],[[0,-1,-1],[-2,-1,-1]],[[0,-1,0,1],[-2,1,1]],[[0,-1,-2,-1],[-2,-1,-1]],[[0,0,2,2],[0,4,2]],[[],[0,0,-2]],[[0,0,-2,-3,-1],[0,-4,-3,-1]],[[0,0,0,1,1],[0,0,3,1]],[[0,2,3,0,-1],[4,0,-3,-1]],[[0,2,3,2,1],[4,4,3,1]]]) ↔ Exclusions.check_I_00100 x := by
  rw [Gate.dedup]
  change Gate.test x ([[0,0,0,-8,-8,-4]],[[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[-2,-1]],[[-2,-1,-1],[-2,-1]],[[2,1,-1],[-2,-1]],[[0,0,-1],[-4,-2]],[[0,0,-1],[]],[[0,-2,-2],[-4,-2]],[[0,2],[]],[[0,-2,-1,1],[-4,0,1]],[[0,2,1,1],[4,4,1]],[[0,2,3],[4,2]],[[0,-2,-3,-2],[-4,-6,-2]],[[0,1,1]],[[],[-2]],[[0,-2,-2],[-2]],[[0,-1,-1],[-2,1,1]],[[0,-1,-1],[-2,-1,-1]],[[0,-1,0,1],[-2,1,1]],[[0,-1,-2,-1],[-2,-1,-1]],[[0,0,2,2],[0,4,2]],[[],[0,0,-2]],[[0,0,-2,-3,-1],[0,-4,-3,-1]],[[0,0,0,1,1],[0,0,3,1]],[[0,2,3,0,-1],[4,0,-3,-1]],[[0,2,3,2,1],[4,4,3,1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_I_00100,term168,term1,term8,term9,term7,term2,term3,term15,term11,term37,term38,term28,term19,term17,term127,term169,term21,term5,term170,term171,term172,term173,term144,term16,term174,term57,term175,term53,term176,term177,term178,term179,term180,term92,term181,term182,term90,term183,term184,term185,term186,term39,term187,term188,term189,term190,term191,term192,term193,term194]
private theorem valueI (l : List R) :
    Gate.evaluate l true rowI=(Exclusions.evaluated l).i := by
  simp only [Gate.evaluate,rowI,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffI_00010,iffI_00100,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffJ_00000 (x : R) :
    Gate.test x ([[4,0,-1,2,-1],[4,-4,4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2]],[[0,0,-1],[2,-2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,1],[2,-1,1]],[[0,0,-3,1],[2,-5,1]]]) ↔ Exclusions.check_J_00000 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,2,-1],[4,-4,4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2]],[[0,0,-1],[2,-2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,1],[2,-1,1]],[[0,0,-3,1],[2,-5,1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,and_assoc,Exclusions.check_J_00000,term36,term195,term1,term2,term3,term8,term9,term7,term15,term11,term37,term38,term28,term19,term14,term10,term13,term12,term39,term40,term41,term5,term142,term17,term50,term143,term144,term16,term145,term146,term196,term147,term197,term198]
private theorem iffJ_00001 (x : R) :
    Gate.test x ([[4,0,-1,2,-1],[4,4,-4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[0,2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2]],[[0,-2,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,1,1],[-2,3,1]],[[0,-2,-1,1],[-2,-1,1]]]) ↔ Exclusions.check_J_00001 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,2,-1],[4,4,-4]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[2]],[[-1,1],[]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,-1]],[[0,2],[2,1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,-1]],[[2],[2]],[[1,1],[3,-1]],[[1,1],[1,1]],[[2],[3,-1]],[[0,2],[1,1]],[[1,2,-1],[3,-1]],[[1,0,1],[1,1]],[[0,0,-2],[2,-4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2]],[[0,-2,-1],[-2,-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,1,1],[-2,3,1]],[[0,-2,-1,1],[-2,-1,1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,and_assoc,Exclusions.check_J_00001,term36,term199,term1,term2,term3,term8,term9,term7,term15,term11,term37,term38,term28,term19,term14,term10,term13,term12,term39,term40,term41,term5,term17,term127,term169,term21,term170,term171,term172,term173,term144,term16,term200,term201,term176,term202]
private theorem iffJ_10010 (x : R) :
    Gate.test x ([[4,0,-1,-2,-1],[4,-4,-4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2,-2]],[[0,0,-1],[2]],[[0,1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,-1],[2,-1,-1]],[[0,0,1,-1],[2,3,-1]]]) ↔ Exclusions.check_J_10010 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,-2,-1],[4,-4,-4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,1]],[[0,2,-1],[2,-1]],[[0,0,-1],[2,-1]],[[0,1,-1],[2]],[[0,1,-1],[2,-2]],[[0,2,-1],[2,-2]],[[0,0,-1],[2]],[[0,1,-2],[2,-2]],[[0,0,0,1],[0,0,1]],[[0,0,-2,1],[0,-4,1]],[[0,2,-1,-1],[2,-1,-1]],[[0,0,1,-1],[2,3,-1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,and_assoc,Exclusions.check_J_10010,term42,term203,term1,term2,term4,term3,term5,term8,term9,term7,term15,term11,term37,term38,term28,term19,term41,term14,term43,term12,term44,term45,term46,term142,term17,term50,term143,term144,term16,term145,term146,term149,term204,term205,term206]
private theorem iffJ_10011 (x : R) :
    Gate.test x ([[4,0,-1,-2,-1],[4,4,4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,-2],[-2]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2,-2]],[[0,-2,-1],[-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,-3,-1],[-2,-5,-1]],[[0,-2,-1,-1],[-2,-1,-1]]]) ↔ Exclusions.check_J_10011 x := by
  rw [Gate.dedup]
  change Gate.test x ([[4,0,-1,-2,-1],[4,4,4]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[1,1],[1]],[[-1,1],[1]],[[0,1],[2]],[[0,1],[]],[[1,1],[]],[[-1,1],[2]],[[0,-1]],[[],[2]],[[0,2],[2]],[[0,1],[2,-1]],[[0,1],[2,1]],[[],[2,1]],[[0,2],[2,-1]],[[0,1,-1],[2,-1]],[[0,1,1],[2,1]],[[1,1]],[[2],[-2]],[[0,-2],[-2]],[[1,-1],[-1,1]],[[1,-1],[-3,-1]],[[2],[-3,-1]],[[0,-2],[-1,1]],[[1,0,1],[-1,1]],[[1,-2,-1],[-3,-1]],[[0,0,2],[2,4]],[[0,1]],[[0,0,-1],[-2,-1]],[[0,-2,-1],[-2,-1]],[[0,-1,-1],[-2]],[[0,-1,-1],[-2,-2]],[[0,0,-1],[-2,-2]],[[0,-2,-1],[-2]],[[0,-1],[-2]],[[0,-1,-2],[-2,-2]],[[0,0,2,1],[0,4,1]],[[0,0,0,1],[0,0,1]],[[0,0,-3,-1],[-2,-5,-1]],[[0,-2,-1,-1],[-2,-1,-1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,and_assoc,Exclusions.check_J_10011,term42,term207,term1,term2,term4,term3,term5,term8,term9,term7,term15,term11,term37,term38,term28,term19,term41,term14,term43,term12,term44,term45,term46,term17,term127,term169,term21,term170,term171,term172,term173,term144,term16,term208,term209,term210,term174]
private theorem valueJ (l : List R) :
    Gate.evaluate l true rowJ=(Exclusions.evaluated l).j := by
  simp only [Gate.evaluate,rowJ,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,ite_true,iffJ_00000,iffJ_00001,iffJ_10010,iffJ_10011,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffK_00100 (x : R) :
    Gate.test x ([[7]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[1],[1]],[[-3]],[[-4],[-3]],[[2],[-3]],[[-1],[-6]],[[-1],[]],[[-4],[-6]],[[2],[]],[[-2],[-3]],[[4],[9]],[[5],[6]],[[-7],[-12]],[[1]],[[4],[5]],[[2],[5]],[[3],[6]],[[3],[4]],[[4],[6]],[[2],[4]],[[-2],[-3]],[[-4],[-7]],[[1],[2]],[[5],[8]],[[-10],[-18]],[[-8],[-12]]]) ↔ Exclusions.check_K_00100 R := by
  rw [Gate.dedup]
  change Gate.test x ([[7]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[2],[3]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[3],[5]],[[-3]],[[-4],[-3]],[[2],[-3]],[[-1],[-6]],[[-1],[]],[[-4],[-6]],[[2],[]],[[-2],[-3]],[[4],[9]],[[5],[6]],[[-7],[-12]],[[4],[5]],[[2],[5]],[[3],[6]],[[3],[4]],[[4],[6]],[[2],[4]],[[-4],[-7]],[[5],[8]],[[-10],[-18]],[[-8],[-12]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_K_00100,term211,term1,term2,term3,term4,term0,term30,term5,term31,term29,term34,term32,term137,term35,term212,term140,term139,term213,term214,term215]
private theorem iffK_11001 (x : R) :
    Gate.test x ([[7]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[3]],[[2],[3]],[[-4],[3]],[[-1],[6]],[[-1],[]],[[2],[]],[[-4],[6]],[[-2],[3]],[[4],[-9]],[[-7],[12]],[[5],[-6]],[[1]],[[-2],[5]],[[-4],[5]],[[-3],[6]],[[-3],[4]],[[-2],[4]],[[-4],[6]],[[2],[-3]],[[4],[-7]],[[-5],[8]],[[-1],[2]],[[-10],[18]],[[-8],[12]]]) ↔ Exclusions.check_K_11001 R := by
  rw [Gate.dedup]
  change Gate.test x ([[7]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-3],[3]],[[-2],[4]],[[-1],[2]],[[-3],[4]],[[1],[-1]],[[3],[-5]],[[3]],[[2],[3]],[[-4],[3]],[[-1],[6]],[[-1],[]],[[2],[]],[[-4],[6]],[[4],[-9]],[[-7],[12]],[[5],[-6]],[[-2],[5]],[[-4],[5]],[[-3],[6]],[[2],[-3]],[[4],[-7]],[[-5],[8]],[[-10],[18]],[[-8],[12]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_K_11001,term211,term1,term2,term4,term3,term5,term0,term30,term32,term33,term31,term35,term136,term212,term138,term29,term34,term139,term213,term216,term215]
private theorem valueK (l : List R) :
    Gate.evaluate l false rowK=(Exclusions.evaluated l).k := by
  simp only [Gate.evaluate,rowK,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffK_00100,iffK_11001,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
private theorem iffL_00001 (x : R) :
    Gate.test x ([[24]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[1]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[1],[]],[[-1]],[[],[2]],[[2],[2]],[[1],[1]],[[1],[3]],[[],[1]],[[2],[3]],[[-1],[1]],[[3],[3]],[[-1]],[[2],[2]],[[4],[2]],[[3],[1]],[[3],[3]],[[2],[1]],[[4],[3]],[[1],[1]],[[5],[3]],[[-4],[-4]],[[-2],[]],[[1]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[],[-2]],[[-4],[-4]],[[3],[5]],[[1],[1]],[[5],[5]],[[-1],[1]]]) ↔ Exclusions.check_L_00001 R := by
  rw [Gate.dedup]
  change Gate.test x ([[24]],[[[1]],[[2],[1]],[[],[1]],[[1],[2]],[[1],[]],[[3],[1]],[[1],[1]],[[2],[2]],[[2],[]],[[3],[2]],[[-1]],[[],[2]],[[1],[3]],[[2],[3]],[[-1],[1]],[[3],[3]],[[4],[2]],[[4],[3]],[[5],[3]],[[-4],[-4]],[[-2],[]],[[-1],[-3]],[[-3],[-3]],[[-2],[-2]],[[-2],[-4]],[[-1],[-2]],[[-3],[-4]],[[],[-2]],[[3],[5]],[[5],[5]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_L_00001,term217,term1,term2,term3,term0,term4,term32,term29,term31,term5,term30]
private theorem iffL_10110 (x : R) :
    Gate.test x ([[24]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[1],[]],[[3],[-2]],[[-1]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[1]],[[-2],[2]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[1],[-1]],[[2],[]],[[4],[-4]],[[1]],[[-1],[3]],[[-3],[3]],[[-2],[4]],[[-2],[2]],[[-1],[2]],[[-3],[4]],[[4],[-4]],[[],[-2]],[[1],[-1]],[[3],[-5]],[[-5],[5]],[[1],[1]]]) ↔ Exclusions.check_L_10110 R := by
  rw [Gate.dedup]
  change Gate.test x ([[24]],[[[1]],[[2],[-1]],[[],[-1]],[[1],[]],[[1],[-2]],[[-1]],[[1],[-1]],[[3],[-1]],[[2],[-2]],[[2],[]],[[3],[-2]],[[-2],[2]],[[],[2]],[[-1],[1]],[[-1],[3]],[[-2],[3]],[[],[1]],[[-1],[-1]],[[3],[-3]],[[-4],[2]],[[-3],[3]],[[-3],[1]],[[-2],[1]],[[-4],[3]],[[5],[-3]],[[4],[-4]],[[-2],[4]],[[-1],[2]],[[-3],[4]],[[],[-2]],[[3],[-5]],[[-5],[5]],[[1],[1]]]) ↔ _
  simp only [Gate.test,Gate.eqn,Gate.endEq,Gate.row,Gate.endRows,Gate.one,Gate.two,
    and_true,Exclusions.check_L_10110,term217,term1,term2,term4,term3,term5,term0,term30,term31,term29,term32,term33]
private theorem valueL (l : List R) :
    Gate.evaluate l false rowL=(Exclusions.evaluated l).l := by
  simp only [Gate.evaluate,rowL,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Gate.contribution,Bool.false_eq_true,ite_false,Assignments.ind,iffL_00001,iffL_10110,Exclusions.evaluated,Int.add_zero,Int.add_assoc]
noncomputable def values {K : Type} [CommRing K] (l : List K) : Rows.Cores :=
  ⟨Gate.evaluate l false rowA,
   Gate.evaluate l true rowB,
   Gate.evaluate l false rowC,
   Gate.evaluate l true rowD,
   Gate.evaluate l false rowE,
   Gate.evaluate l true rowF,
   Gate.evaluate l true rowG,
   Gate.evaluate l false rowH,
   Gate.evaluate l true rowI,
   Gate.evaluate l true rowJ,
   Gate.evaluate l false rowK,
   Gate.evaluate l false rowL⟩
theorem closed (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (two : (2:R)≠0) (three : (3:R)≠0) (five : (5:R)≠0) :
    values l=⟨0,4+2*Roots.chi (-1:R)+2*Roots.chi (2:R),0,2+2*Roots.chi (-7:R),0,
      4+2*Roots.chi (5:R)+2*Roots.chi (-3:R),8,0,2+2*Roots.chi (-1:R),0,
      2*(if (7:R)=0 then 1 else 0),0⟩ := by
  rw [←Exclusions.evaluate l nd full ⟨two,three,five⟩,values]
  rw [valueA,valueB,valueC,valueD,valueE,valueF,valueG,valueH,valueI,valueJ,valueK,valueL]
end Ledger
end
section
-- AtSmall
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear Gate Ledger
namespace AtSmall
variable {p : Nat} [NeZero p]
def passes (x : Fin p) (s : Bans.System) :=
  s.1.all (fun q => decide (atX x q=0)) &&
    s.2.all (fun g => g.any (fun q => decide (atX x q≠0)))
def term (l : List (Fin p)) (b : Bool) (s : Bans.System) :=
  if b then ((l.filter (fun x => passes x s)).length:Int)
  else hit (passes (0:Fin p) s)
def count (l : List (Fin p)) (b : Bool) (q : List Entry) :=
  total q (fun r => term l b r.2)
def direct (p : Nat) [NeZero p] : Rows.Cores :=
  let f := count (List.finRange p)
  ⟨f false rowA,f true rowB,f false rowC,f true rowD,f false rowE,f true rowF,
    f true rowG,f false rowH,f true rowI,f true rowJ,f false rowK,f false rowL⟩
theorem iffTest (x : Fin p) (s : Bans.System) : passes x s=true ↔ Gate.test x s := by
  simp [passes,Gate.test,vanishing,permits,nonzero,List.all_eq_true,List.any_eq_true]
theorem agree (l : List (Fin p)) (b : Bool) (s : Bans.System) :
    Gate.contribution l b s=term l b s := by
  classical
  cases b
  · simp only [Gate.contribution,term,Assignments.ind,hit,Bool.false_eq_true,ite_false]
    have := iffTest (0:Fin p) s
    split <;> split <;> grind
  · simp only [Gate.contribution,term,ite_true,Tally.size]
    congr 2
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,iffTest]
theorem exactCount (l : List (Fin p)) (b : Bool) (q : List Entry) :
    Gate.evaluate l b q=count l b q := eq_total _ _ _ (fun _ _ => agree _ _ _)
theorem correct (p : Nat) [NeZero p] :
    Ledger.values (List.finRange p)=direct p := by
  simp only [Ledger.values,direct,exactCount]
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem three : Rows.rows 3 (direct 3)=[(20,0),(61,3),(182,0)] := by decide +kernel
theorem five : Rows.rows 5 (direct 5)=[(50,10),(265,133),(1302,406)] := by decide +kernel
end AtSmall
end
section
-- JoinSeven
open Lean.Grind Sieve Labelled Polys Bans Atlas Schedules Strings Clear Gate Ledger Strata Residues BothTables
namespace JoinSeven
noncomputable def graphs (p : Nat) [NeZero p] : Rows.Cores :=
  ⟨SixTable.A p,B p,C p,SixTable.D p,SixTable.E p,F p,G p,H p,I p,J p,K p,L p⟩
def last (p : Int) (c : Rows.Cores) := (Rows.rows p c)[2]?.getD (0,0)
variable {p : Nat} [NeZero p]
theorem single (hp : prime p) (odd : p%2=1) (d : Spec) (l : List Entry)
    (m : (d,l) ∈ sheet.zip book) :
    Pin.fixed (Fin p) d.1 d.2.1 d.2.2.1 d.2.2.2.1 =
      Gate.evaluate (List.finRange p) (varying d) l := by
  obtain ⟨_,_,_,_,_,_,_,w⟩ := Bridge.certificate hp odd
  rw [(w d l m).2.2.2,Gate.sum]
set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
theorem fixedA (hp : prime p) (odd : p%2=1) :
    SixTable.A p=Gate.evaluate (List.finRange p) false rowA := by
  let d : Spec := (4,(Computation.decode [101,102,103,112,113,123]),0,1,[2,3])
  have m : (d,rowA) ∈ sheet.zip book := by
    exact .head _
  have h := single hp odd d rowA m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedB (hp : prime p) (odd : p%2=1) :
    B p=Gate.evaluate (List.finRange p) true rowB := by
  let d : Spec := (6,(Computation.decode [1,102,103,114,115,123,124,135,145]),0,2,[3,4,5,1])
  have m : (d,rowB) ∈ sheet.zip book := by
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowB m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedC (hp : prime p) (odd : p%2=1) :
    C p=Gate.evaluate (List.finRange p) false rowC := by
  let d : Spec := (6,(Computation.decode [1,102,104,113,115,124,125,134,135,145]),0,2,[4,5,3,1])
  have m : (d,rowC) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowC m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedD (hp : prime p) (odd : p%2=1) :
    SixTable.D p=Gate.evaluate (List.finRange p) true rowD := by
  let d : Spec := (6,(Computation.decode [101,102,103,112,114,125,134,135,145]),0,1,[2,3,4,5])
  have m : (d,rowD) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowD m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedE (hp : prime p) (odd : p%2=1) :
    SixTable.E p=Gate.evaluate (List.finRange p) false rowE := by
  let d : Spec := (6,(Computation.decode [101,102,105,113,115,124,125,134,135,145]),0,1,[5,2,3,4])
  have m : (d,rowE) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowE m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedF (hp : prime p) (odd : p%2=1) :
    F p=Gate.evaluate (List.finRange p) true rowF := by
  let d : Spec := (7,(Computation.decode [101,102,103,112,114,126,135,136,145,146,156]),0,1,[2,3,6,4,5])
  have m : (d,rowF) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowF m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedG (hp : prime p) (odd : p%2=1) :
    G p=Gate.evaluate (List.finRange p) true rowG := by
  let d : Spec := (7,(Computation.decode [101,102,103,112,116,126,134,135,145,146,156]),0,1,[2,6,3,4,5])
  have m : (d,rowG) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowG m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedH (hp : prime p) (odd : p%2=1) :
    H p=Gate.evaluate (List.finRange p) false rowH := by
  let d : Spec := (7,(Computation.decode [101,102,103,114,115,124,126,135,136,145,146,156]),1,4,[5,6,2,0,3])
  have m : (d,rowH) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowH m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedI (hp : prime p) (odd : p%2=1) :
    I p=Gate.evaluate (List.finRange p) true rowI := by
  let d : Spec := (7,(Computation.decode [101,102,103,114,115,124,126,135,136,146,156]),0,1,[2,4,6,3,5])
  have m : (d,rowI) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowI m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedJ (hp : prime p) (odd : p%2=1) :
    J p=Gate.evaluate (List.finRange p) true rowJ := by
  let d : Spec := (7,(Computation.decode [101,102,104,112,115,126,134,135,136,145,146,156]),0,1,[2,4,5,6,3])
  have m : (d,rowJ) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowJ m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedK (hp : prime p) (odd : p%2=1) :
    K p=Gate.evaluate (List.finRange p) false rowK := by
  let d : Spec := (7,(Computation.decode [101,102,104,113,115,124,126,135,136,145,146,156]),0,2,[4,6,5,1,3])
  have m : (d,rowK) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowK m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedL (hp : prime p) (odd : p%2=1) :
    L p=Gate.evaluate (List.finRange p) false rowL := by
  let d : Spec := (7,(Computation.decode [101,102,106,113,116,124,126,135,136,145,146,156]),0,1,[6,2,3,4,5])
  have m : (d,rowL) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := single hp odd d rowL m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem twelve (hp : prime p) (odd : p%2=1) :
    graphs p=Ledger.values (List.finRange p) := by
  rw [graphs,Ledger.values,Rows.Cores.mk.injEq]
  exact ⟨fixedA hp odd,fixedB hp odd,
    fixedC hp odd,fixedD hp odd,
    fixedE hp odd,fixedF hp odd,
    fixedG hp odd,fixedH hp odd,
    fixedI hp odd,fixedJ hp odd,
    fixedK hp odd,fixedL hp odd⟩
theorem row (p : Nat) [NeZero p] :
    (seven p false,seven p true) = last p (graphs p) := by
  simp only [last,Rows.rows,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD,
    seven,SevenTable.mainTerm,graphs,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq]
  constructor <;> grind
noncomputable def words (p : Nat) [NeZero p] : Int × Int :=
  (((solutions p 7).filter rr).length,((@solutions (2*p) 7 (Strata.oc._proof_1 p)).filter (oc p)).length)
theorem all (hp : prime p) (odd : p%2=1) :
    words p=last p (Ledger.values (List.finRange p)) := by
  obtain ⟨_,_,r,o⟩ := BothTables.from_words hp odd
  rw [words,r,o,row,twelve hp odd]
theorem three : words 3=(182,0) := by
  have h : prime 3 := by
    refine ⟨by decide,?_⟩
    intro d m
    have : d≤3 := Nat.le_of_dvd (by decide) m
    have t : ∀ d : Fin 4, d.val ∣ 3 → d.val=1 ∨ d.val=3 := by decide
    exact t ⟨d,by omega⟩ m
  rw [all h (by decide),AtSmall.correct,last]
  change (Rows.rows 3 (AtSmall.direct 3))[2]?.getD (0,0)=(182,0)
  rw [AtSmall.three]
  rfl
theorem five : words 5=(1302,406) := by
  have h : prime 5 := by
    refine ⟨by decide,?_⟩
    intro d m
    have : d≤5 := Nat.le_of_dvd (by decide) m
    have t : ∀ d : Fin 6, d.val ∣ 5 → d.val=1 ∨ d.val=5 := by decide
    exact t ⟨d,by omega⟩ m
  rw [all h (by decide),AtSmall.correct,last]
  change (Rows.rows 5 (AtSmall.direct 5))[2]?.getD (0,0)=(1302,406)
  rw [AtSmall.five]
  rfl
end JoinSeven
end
section
-- SevenWords
open Lean.Grind Strata Residues JoinSeven
open scoped Classical
namespace SevenWords
variable {p : Nat} [NeZero p]
noncomputable def chi (x : Fin p) : Int :=
  if x=0 then 0 else if ∃ y : Fin p, y*y=x then 1 else -1
theorem delta (big : 7≤p) : (7:Fin p)=0 ↔ p=7 := by
  constructor
  · intro h
    have t := congrArg Fin.val h
    change 7%p=0 at t
    by_cases r : p=7
    · exact r
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  · rintro rfl
    rfl
noncomputable def red (p : Nat) [NeZero p] : Int :=
  56*(p:Int)^3-658*(p:Int)^2+3808*p-8876
    -56*chi (-1:Fin p)-28*chi (2:Fin p)-98*chi (-7:Fin p)
    -56*(chi (5:Fin p)+chi (-3:Fin p))+98*(if p=7 then 1 else 0)
noncomputable def obstructed (p : Nat) [NeZero p] : Int :=
  406*(p:Int)^3-7924*(p:Int)^2+57414*p-151102
    -980*chi (-1:Fin p)-476*chi (2:Fin p)-1806*chi (-7:Fin p)
    -1064*(chi (5:Fin p)+chi (-3:Fin p))+2058*(if p=7 then 1 else 0)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
theorem closed (hp : prime p) (odd : p%2=1) (big : 7≤p) :
    JoinSeven.words p=(red p,obstructed p) := by
  letI : Inv (Fin p) := ⟨inv hp⟩
  letI : Div (Fin p) := ⟨fun x y => x*inv hp y⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨power hp⟩
  letI : Field (Fin p) := Field.mk (fun _ _ => rfl) (nontrivial hp)
    (show inv hp 0 = 0 by simp [inv]) (fun {a} e => Residues.cancel hp a e)
    (fun a => Semiring.pow_zero a) (fun a n => Semiring.pow_succ a n) (neg_power hp)
  have two := (Schedules.parameters hp odd).1
  have three : (3:Fin p)≠0 := by
    intro h
    have t := congrArg Fin.val h
    change 3%p=0 at t
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  have five : (5:Fin p)≠0 := by
    intro h
    have t := congrArg Fin.val h
    change 5%p=0 at t
    rw [Nat.mod_eq_of_lt (by omega)] at t
    omega
  rw [JoinSeven.all hp odd,last,
    Ledger.closed _ (List.nodup_finRange p) List.mem_finRange two three five,Rows.collect]
  have e (i : DecidableEq (Fin p)) (x : Fin p) : @Roots.chi (Fin p) _ i x=chi x := by
    unfold Roots.chi chi
    by_cases a : x=0
    · rw [ite_eq_left a,ite_eq_left a]
    rw [ite_eq_right a,ite_eq_right a]
    by_cases b : ∃ y, y*y=x
    · simp only [ite_eq_left b]
    · simp only [ite_eq_right b]
  simp only [e,delta big,red,obstructed]
  rfl
theorem original (hp : prime p) (odd : p%2=1) :
    (((solutions p 7).filter rr).length:Int) =
      (if p=3 then 182 else if p=5 then 1302 else red p) ∧
    (((solutions (2*p) 7).filter (oc p)).length:Int) =
      (if p=3 then 0 else if p=5 then 406 else obstructed p) := by
  have h : JoinSeven.words p=
      (if p=3 then 182 else if p=5 then 1302 else red p,
       if p=3 then 0 else if p=5 then 406 else obstructed p) := by
    by_cases t : p=3
    · subst p;exact JoinSeven.three
    by_cases u : p=5
    · subst p;exact JoinSeven.five
    have := hp.1
    simp only [ite_eq_right t,ite_eq_right u]
    exact closed hp odd (by omega)
  exact Prod.mk.inj h
end SevenWords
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
section
-- FieldSpecial
open Lean.Grind Cuts Sieve Embeddings HexData Wheel FieldMass
open scoped Classical
namespace FieldSpecial
variable {R : Type} [Field R]
theorem excluded (three : (3:R)≠0) (five : (5:R)≠0) (t : Four R) : ¬accepts t := by
  have a : (1:R)≠0 := Ne.symm Field.zero_ne_one
  rcases t with ⟨u,v,w,z⟩
  simp only [accepts,sign]
  grind
theorem wheel_zero (L : List R) (full : ∀ x, x ∈ L)
    (three : (3:R)≠0) (five : (5:R)≠0) :
    ProductSieve.allowed L 6 spokes=0 := by
  unfold ProductSieve.allowed
  rw [← Labelled.mass]
  have e : (FieldWords.sol L 6).filter (fun w => spokes.all (Arcs.flag w))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro w m q
    have a : Anchors.admissible 6 spokes := Batches.admissible 6 420
    let P := Prism.base R
    let v := WalkIndex.pos P (Anchors.route P w)
    have h : v ∈ sectionAt L P 6 spokes :=
      List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨m,q⟩,rfl⟩
    have s := restrict L full P Prism.base_ok 6 (by decide) spokes a v h
    obtain ⟨t,r,_⟩ := Wheel.complete P Prism.base_ok v ⟨Or.inl rfl,Or.inl rfl⟩ s
    exact excluded three five t r
  rw [e]
  rfl
theorem wheel_mass (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (two : (2:R)≠0) (three : (3:R)≠0) (five : (5:R)≠0) :
    H R 6 row9.1=0 := by
  obtain ⟨E,h,f⟩ := index_odd L nd full two
  have a : Anchors.admissible 6 spokes := Batches.admissible 6 420
  have r := Relabel.transport _ (by decide) _ _ _ _ a HexTerminal.row_is_wheel _
    (realize L nd full Field.zero_ne_one E f _ (by decide) _ a)
  rw [evaluate _ _ _ r,wheel_zero L full three five,Int.mul_zero]
theorem prism_value (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (two : (2:R)≠0) (three : (3:R)≠0) :
    ProductSieve.allowed L 6 PrismWalk.s0=30+2*Roots.chi (-7:R) := by
  obtain ⟨n,m,k⟩ := Placements.all_maps L nd full two three
  rw [ProductSieve.allowed,← Labelled.mass]
  have b := PrismCount.match_count _ _ n
    ((FieldWords.nodup L nd 6).filter (fun w => PrismWalk.s0.all (Arcs.flag w))) m
    (by intro w;rw [List.mem_filter,FieldWords.members _ full];grind) two
  rw [←b,k]
theorem prism_mass (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (two : (2:R)≠0) (three : (3:R)≠0) :
    2*H R 6 row2.1 =
      (L.length:Int)*((L.length:Int)^2-1)*(30+2*Roots.chi (-7:R)) := by
  obtain ⟨E,h,f⟩ := index_odd L nd full two
  have a : Anchors.admissible 6 PrismWalk.s0 := Batches.admissible 6 273
  have r := Relabel.transport _ (by decide) _ _ _ _ a JoinSix.prism_row _
    (realize L nd full Field.zero_ne_one E f _ (by decide) _ a)
  rw [evaluate _ _ _ r,←Int.mul_assoc,h.2.2,prism_value L nd full two three]
end FieldSpecial
end
section
-- FieldSix
open Lean.Grind Cuts Farey Sieve Labelled Delete Assignments Integrate SumRows Embeddings
open HexData Batches FieldWeights FieldSpecial FieldWords ProductCuts
open HexTerminal (rest)
open scoped Classical
namespace FieldSix
variable {R : Type} [Field R]
theorem remove (R : Type) [Field R] (o : Bool) (A B : List Row) :
    tabulate R 6 o (A ++ row9 :: B) =
      tabulate R 6 o (A ++ B) + coeff o row9 * H R 6 row9.1 := by
  simp only [tabulate,total,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega
theorem split (R : Type) [Field R] (o : Bool) :
    tabulate R 6 o table=tabulate R 6 o rest +
      (if o then -66 else -6) * H R 6 row9.1 := by
  have e : coeff o row9 = if o then -66 else -6 := by cases o <;> rfl
  rw [←e]
  exact remove R o (table.take 9) (table.drop 10)
theorem cardinality (L : List R) (full : ∀ x, x ∈ L) (p : Nat) [IsCharP R p] :
    p ≤ L.length := by
  let f (i : Nat) : R := OfNat.ofNat i
  have nd : ((List.range p).map f).Nodup := by
    apply Strata.nodup_map _ _ List.nodup_range
    intro x hx y hy e
    have z := (IsCharP.ofNat_ext_iff (α:=R) (p:=p) (x:=x) (y:=y)).mp e
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hx),Nat.mod_eq_of_lt (List.mem_range.mp hy)] at z
    exact z
  simpa using nd.length_le_of_subset (l₂:=L) (fun x _ => full x)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem graph_sums (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (two : (2:R)≠0) (three : (3:R)≠0) :
    2*tabulate R 6 false rest =
      (L.length:Int)*((L.length:Int)^2-1)*(38*(L.length:Int)^2-255*L.length+608+6*Roots.chi (-7:R)) ∧
    2*tabulate R 6 true rest =
      (L.length:Int)*((L.length:Int)^2-1)*(161*(L.length:Int)^2-1740*L.length+4994+54*Roots.chi (-7:R)) := by
  obtain ⟨X,h⟩ := transversal_exists L full
  have q : good X (L.length:Int) := ⟨h,two,three,L,nd,full,rfl⟩
  have size := (sizes L nd full two X h seed).1
  have j (r : Row) (m : r ∈ table) : amount X r=H R 6 r.1 :=
    IndexSum.from_index _ h 6 _ (JoinSix.bound r m) _ ((Extension.six L nd full two).1 _ m)
  have t (o : Bool) : tabulate R 6 o rest=column X o rest := by
    apply eq_total
    intro r m
    rw [termAt,j _ (JoinSix.included _ m)]
    rfl
  obtain ⟨a,b⟩ := collected q
  have d := prism_mass L nd full two three
  rw [t,t,a,b,j row2 JoinSix.member]
  constructor <;> grind
theorem original (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (p : Nat) [IsCharP R p] (big : 7≤p) :
    (((sol L 6).filter rr).length:Int) =
      38*(L.length:Int)^2-255*L.length+608+6*Roots.chi (-7:R) ∧
    (((sol (alphabet L) 6).filter oc).length:Int) =
      161*(L.length:Int)^2-1740*L.length+4994+54*Roots.chi (-7:R) := by
  obtain ⟨two,three,five,_⟩ := Extension.characteristics R p big
  have size := cardinality L full p
  have ge : 5≤L.length := by omega
  obtain ⟨_,a,b⟩ := Extension.six L nd full two
  have e := wheel_mass L nd full two three five
  rw [split,e,Int.mul_zero,Int.add_zero] at a b
  obtain ⟨u,v⟩ := graph_sums L nd full two three
  exact ⟨SixWords.cancel_edges ge _ _ (a.trans u),SixWords.cancel_edges ge _ _ (b.trans v)⟩
end FieldSix
end
section
-- FieldPin
open Lean.Grind Cuts Strata Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Embeddings Computation DistinctIndex FullMaps Bases Pin
open scoped Classical
namespace FieldPin
variable {R : Type} [Field R]
theorem all_maps (l : List R) (full : ∀ x, x ∈ l) (n : Nat) :
    ∃ L : List (MapV R), Embeddings.index n [] L := by
  obtain ⟨X,h⟩ := transversal_exists l full
  exact ⟨maps X n,complete X h n⟩
theorem count_catalogue (l : List R) (full : ∀ x, x ∈ l) {n : Nat} {g : Tests} {a b : Nat}
    (t : fits n g a b) (D : List (MapV R)) (d : catalogue n g a b D) :
    fixed R n g a b=(D.length:Int) := by
  obtain ⟨L,u⟩ := all_maps l full n
  exact placements t L u D d
theorem normalized (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0)
    {n : Nat} {g : Tests} {a b : Nat} (t : fits n g a b) :
    2*value R n g=(l.length:Int)*((l.length:Int)^2-1)*fixed R n g a b := by
  obtain ⟨L,v⟩ := all_maps l full n
  obtain ⟨E,k,w⟩ := FieldMass.index_odd l nd full two
  let f (x : MapV R) (P : Mat R) := ind (meets n g a b P x)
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
      total E (fun _ => fixed R n g a b) :=
    eq_total _ _ _ fun P m => uniform t L v P (w.1 P m)
  rw [DistinctIndex.from_index _ _ t.1 _ v,e,swap,j,entries,←Int.mul_assoc,k.2.2]
end FieldPin
end
section
-- FieldHept
open Lean.Grind Cuts Sieve Labelled Farey Assignments Integrate Delete GraphMass
open Embeddings Computation DistinctIndex FullMaps Pin SevenData FourCheck Batches
open FieldWords ProductCuts FieldWeights
namespace FieldHept
noncomputable def A (R : Type) [Field R] := fixed R 4 (decode [101,102,103,112,113,123]) 0 1
noncomputable def B (R : Type) [Field R] := fixed R 6 (decode [1,102,103,114,115,123,124,135,145]) 0 2
noncomputable def C (R : Type) [Field R] := fixed R 6 (decode [1,102,104,113,115,124,125,134,135,145]) 0 2
noncomputable def D (R : Type) [Field R] := fixed R 6 (decode [101,102,103,112,114,125,134,135,145]) 0 1
noncomputable def E (R : Type) [Field R] := fixed R 6 (decode [101,102,105,113,115,124,125,134,135,145]) 0 1
noncomputable def F (R : Type) [Field R] := fixed R 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) 0 1
noncomputable def G (R : Type) [Field R] := fixed R 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) 0 1
noncomputable def H (R : Type) [Field R] := fixed R 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) 1 4
noncomputable def I (R : Type) [Field R] := fixed R 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) 0 1
noncomputable def J (R : Type) [Field R] := fixed R 7 (decode [101,102,104,112,115,126,134,135,136,145,146,156]) 0 1
noncomputable def K (R : Type) [Field R] := fixed R 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) 0 2
noncomputable def L (R : Type) [Field R] := fixed R 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156]) 0 1
variable {R : Type} [Field R]
noncomputable def seven (R : Type) [Field R] (q : Int) (o : Bool) :=
  SevenTable.mainTerm o q +
  (if o then 294*q^2-6020*q+31738 else 14*q^2-294*q+1603) * A R +
  (if o then -238 else -14) * B R +
  (if o then 1120 else 56) * C R +
  (if o then -903 else -49) * D R +
  (if o then 1967 else 91) * E R +
  (if o then -532 else -28) * F R +
  (if o then -147 else -7) * G R +
  (if o then 294 else 14) * H R +
  (if o then -252 else -14) * I R +
  (if o then 294 else 14) * J R +
  (if o then 1029 else 49) * K R +
  (if o then 140 else 7) * L R
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem rebase (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (o : Bool) :
    (l.length:Int)*((l.length:Int)^2-1)*SevenTable.mainTerm o l.length + 2*SevenTable.residual R o l.length =
      (l.length:Int)*((l.length:Int)^2-1)*seven R l.length o := by
  have tA : 2*value R 4 (decode [101,102,103,112,113,123]) =
      (l.length:Int)*((l.length:Int)^2-1)*A R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tB : 2*value R 6 (decode [1,102,103,114,115,123,124,135,145]) =
      (l.length:Int)*((l.length:Int)^2-1)*B R :=
    FieldPin.normalized l nd full two (a:=0) (b:=2) (by unfold Pin.fits;decide +kernel)
  have tC : 2*value R 6 (decode [1,102,104,113,115,124,125,134,135,145]) =
      (l.length:Int)*((l.length:Int)^2-1)*C R :=
    FieldPin.normalized l nd full two (a:=0) (b:=2) (by unfold Pin.fits;decide +kernel)
  have tD : 2*value R 6 (decode [101,102,103,112,114,125,134,135,145]) =
      (l.length:Int)*((l.length:Int)^2-1)*D R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tE : 2*value R 6 (decode [101,102,105,113,115,124,125,134,135,145]) =
      (l.length:Int)*((l.length:Int)^2-1)*E R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tF : 2*value R 7 (decode [101,102,103,112,114,126,135,136,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*F R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tG : 2*value R 7 (decode [101,102,103,112,116,126,134,135,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*G R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tH : 2*value R 7 (decode [101,102,103,114,115,124,126,135,136,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*H R :=
    FieldPin.normalized l nd full two (a:=1) (b:=4) (by unfold Pin.fits;decide +kernel)
  have tI : 2*value R 7 (decode [101,102,103,114,115,124,126,135,136,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*I R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tJ : 2*value R 7 (decode [101,102,104,112,115,126,134,135,136,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*J R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  have tK : 2*value R 7 (decode [101,102,104,113,115,124,126,135,136,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*K R :=
    FieldPin.normalized l nd full two (a:=0) (b:=2) (by unfold Pin.fits;decide +kernel)
  have tL : 2*value R 7 (decode [101,102,106,113,116,124,126,135,136,145,146,156]) =
      (l.length:Int)*((l.length:Int)^2-1)*L R :=
    FieldPin.normalized l nd full two (a:=0) (b:=1) (by unfold Pin.fits;decide +kernel)
  cases o <;> simp only [SevenTable.residual,seven,Bool.false_eq_true,ite_false,ite_true] <;> grind
theorem from_words (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (p : Nat) [IsCharP R p] (big : 7≤p) :
    (((sol l 7).filter rr).length:Int)=seven R l.length false ∧
    (((sol (alphabet l) 7).filter oc).length:Int)=seven R l.length true := by
  obtain ⟨two,three,_,_⟩ := Extension.characteristics R p big
  have sums (o : Bool) :
      2*tabulate R 7 o table = (l.length:Int)*((l.length:Int)^2-1)*seven R l.length o := by
    obtain ⟨X,h⟩ := transversal_exists l full
    have q : good X (l.length:Int) := ⟨h,two,three,l,nd,full,rfl⟩
    have size := (sizes l nd full two X h seed).1
    have t : tabulate R 7 o table=column X o table := by
      apply Labelled.eq_total
      intro r m
      have e : FourCheck.value X r=Embeddings.H R 7 r.1 := IndexSum.from_index _ h 7 _ (bound r m) _
        ((Extension.seven l nd full two).1 r m)
      rw [e]
      rfl
    rw [t,drop_zero q]
    exact (SevenLinear.combine q size o).trans ((SevenTable.translate q size o).trans
      (rebase l nd full two o))
  have sz := FieldSix.cardinality l full p
  have ge : 5≤l.length := by omega
  obtain ⟨_,a,b⟩ := Extension.seven l nd full two
  exact ⟨SixWords.cancel_edges ge _ _ (a.trans (sums false)),
    SixWords.cancel_edges ge _ _ (b.trans (sums true))⟩
end FieldHept
end
section
-- FieldSchedule
open Lean.Grind Cuts Embeddings Sieve Labelled Farey Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Computation
open Schedules (Spec guide proper sheet verified)
open scoped Classical
namespace FieldSchedule
variable {R : Type} [Field R]
noncomputable def check (d : Spec) (x : MapV R) :=
  hit (decide (live d.1 x ∧ Pin.meets d.1 d.2.1 d.2.2.1 d.2.2.2.1 (Pin.initial R) x))
noncomputable def weight (l : List R) (d : Spec) (bits : List Nat) :=
  total (inputs l (guide d)) fun z =>
    run (fun x => x⁻¹) (check d) z (guide d) (beginAt R d.2.2.1) bits
theorem parameters (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    params l (fun x => x⁻¹) := ⟨two,fun _ e => Field.mul_inv_cancel e,nd,full⟩
theorem certify (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) (d : Spec) (h : proper d) :
    Pin.fixed R d.1 d.2.1 d.2.2.1 d.2.2.2.1 =
      total (codes (guide d)) (weight l d) := by
  obtain ⟨n,g,a,b,u⟩ := d
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨x,y,z,t,r⟩,ok⟩,m⟩ := h
  have v : Pin.fits n g a b := ⟨x,y,z,t⟩
  have cat := Arrange.complete (parameters l nd full two) v r ok
  rw [FieldPin.count_catalogue l full v _ cat,Arrange.keep,Labelled.mass]
  change total (play _ _ _ _ _ _) (check (R:=R) (n,g,a,b,u))=_
  rw [←tally _ _ _ g [a,b] u _ m]
  unfold layer
  rw [swap]
  rfl
end FieldSchedule
end
section
-- FieldTriples
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
namespace FieldTriples
variable {R : Type} [Field R]
def represents (z : R) (u : T) (a : V R) :=
  atX z (D u)≠0 ∧ atX z (X u)=a.1*atX z (D u) ∧ atX z (Y u)=a.2*atX z (D u)
def matchesAt (z : R) (u : Grid) (x : MapV R) :=
  ∀ i, represents z (u i) (x i)
theorem origin (a : Nat) (z : R) :
    matchesAt z (initial a) (beginAt R a) := by
  intro i
  have t := (constants z).1
  have r := (Field.zero_ne_one (α:=R))
  by_cases e : i=a <;>
    simp only [initial,beginAt,Pin.initial,e,bot,top,ite_true,ite_false,represents,X,Y,D,t] <;>
    simp only [atX] <;> grind
theorem overwrite {z : R} {u : Grid} {x : MapV R} (m : matchesAt z u x)
    (i : Nat) {w : T} {v : V R} (e : represents z w v) :
    matchesAt z (write u i w) (writeAt x i v) := by
  intro j
  by_cases h : i=j <;> simp [write,writeAt,h,e,m j]
theorem nozero (x y : R) : x*y=0 ↔ x=0 ∨ y=0 := by
  constructor
  · intro e
    by_cases h : x=0
    · exact Or.inl h
    have := Field.mul_inv_cancel h
    right
    grind
  · rintro (rfl|rfl) <;> grind
variable {z : R} {u v : T} {a b : V R}
theorem area (r : represents z u a) (s : represents z v b) :
    atX z (det u v)=cross a b * (atX z (D u)*atX z (D v)) := by
  rw [Triples.det,Polys.sub,Polys.mul,Polys.mul,r.2.1,r.2.2,s.2.1,s.2.2,cross]
  grind
theorem nonzero (r : represents z u a) (s : represents z v b) :
    atX z (det u v)=0 ↔ cross a b=0 := by
  rw [area r s,nozero,nozero]
  simp [r.1,s.1]
theorem freeStep (r : represents z u a) (s : represents z v b) :
    represents z (singleStep u v) (free a b z) := by
  have nz : atX z (D v)*atX z (D u)≠0 := by simp [nozero,s.1,r.1]
  simp only [represents,singleStep,Triples.line,X,Y,D,free,Polys.add,Polys.mul,(constants z).2.1] at *
  grind
theorem twoStep (r : represents z u a) (s : represents z v b)
    (k h : Nat) (e : cross a b≠0) :
    represents z (pairStep u v k h) (meet (fun x => x⁻¹) a b (atX z (coeff k h))) := by
  have nz : atX z (det u v)≠0 := mt (nonzero r s).mp e
  have c := Field.mul_inv_cancel e
  have ar := area r s
  simp only [represents,pairStep,Triples.line,X,Y,D,meet,Polys.add,Polys.mul] at *
  grind
theorem choice (k h : Nat) (x : R) :
    atX x (coeff k h) = if k=0 then (0:R) else if h=0 then 1 else -1 := by
  unfold coeff
  split
  · rfl
  split
  · exact (constants x).1
  · exact (constants x).2.2
end FieldTriples
end
section
-- FieldBans
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
namespace FieldBans
variable {R : Type} [Field R]
def avoids (z : R) (b : Groups) :=
  ∀ row ∈ b, ∃ f ∈ row, atX z f ≠ 0
def accepts (z : R) (s : System) :=
  (∀ e ∈ s.1, atX z e=0) ∧ avoids z s.2
variable {z : R} {w v : T} {a b : V R}
theorem pairs (r : represents z w a) (s : represents z v b) :
    avoids z (bothSigns w v) ↔ ¬ same a b := by
  have e := Field.mul_inv_cancel r.1
  have h := Field.mul_inv_cancel s.1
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
theorem apart (l : List Nat) (i : Nat) (fresh : i ∉ l) (x : MapV R) (a : V R) :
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
theorem appendStep {u : Grid} {x : MapV R}
    (m : matchesAt z u x) (r : represents z w a) (l : List Nat) (i : Nat)
    (fresh : i ∉ l) (s : System) :
    (separated l x ∧ accepts z (prepend w l u s)) ↔
      separated (l++[i]) (writeAt x i a) ∧ accepts z s := by
  rw [prefixRows,apart _ _ fresh]
  have samePair (j : Nat) := pairs r (m j)
  simp only [samePair]
  have := r.1
  grind
end FieldBans
end
section
-- FieldResidual
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
open FieldBans
open Residual (square equation finish suited incident)
namespace FieldResidual
variable {R : Type} [Field R]
theorem squares (x y : R) (h : y≠0) :
    (x*y)*(x*y)-y*y=0 ↔ sign x := by
  have t := Field.mul_inv_cancel h
  have s := nozero (x-1) (x+1)
  unfold sign
  grind
theorem vanishes (e : Clause) (k : e.1≤1)
    {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x) :
    atX z (equation u e)=0 ↔
    if e.1=1 then sign (cross (x e.2.1) (x e.2.2))
    else if e.1=0 then cross (x e.2.1) (x e.2.2)=0 else same (x e.2.1) (x e.2.2) := by
  have a := r e.2.1
  have b := r e.2.2
  have nz : atX z (D (u e.2.1))*atX z (D (u e.2.2))≠0 := by
    simp [nozero,a.1,b.1]
  by_cases h : e.1=1
  · simp only [equation,h,ite_true,square,Polys.sub,Polys.mul,area a b]
    exact squares _ _ nz
  · have t : e.1=0 := by omega
    simp only [equation,t,Nat.zero_ne_one,ite_false,ite_true,square,Polys.sub,Polys.mul,atX]
    have f := nonzero a b
    have := nozero (atX z (det (u e.2.1) (u e.2.2))) (atX z (det (u e.2.1) (u e.2.2)))
    grind
theorem allEdges {d : Spec} (h : suited d)
    {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x) :
    accepts z (finish d.2.1 u) ↔ matchTests d.2.1 x := by
  simp only [suited,Bool.and_eq_true] at h
  have kind (e : Clause) (m : e ∈ d.2.1) : e.1≤1 :=
    _root_.of_decide_eq_true (List.all_eq_true.mp h.1 e m)
  constructor
  · intro t e m
    apply (vanishes e (kind e m) r).mp
    by_cases v : (equation u e).isEmpty
    · rw [List.isEmpty_iff.mp v,atX]
    exact t.1 _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,List.mem_reverse.mpr m,rfl⟩,by simp [v]⟩)
  · intro t
    refine ⟨?_,by simp [finish,avoids]⟩
    intro q b
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp b).1
    rw [List.mem_reverse] at m
    exact (vanishes e (kind e m) r).mpr (t e m)
private theorem notUnit (y z : R)
    (e : 0*y-0*z=1 ∨ 0*y-0*z= -1) : False := by
  apply (Field.zero_ne_one (α:=R))
  rcases e with e|e <;> grind
theorem alive {d : Spec} (h : suited d) (x : MapV R)
    (r : matchTests d.2.1 x) : live d.1 x := by
  simp only [suited,Bool.and_eq_true] at h
  intro i m e
  obtain ⟨j,_,t⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h.2 i (List.mem_range.mpr m))
  have u : sign (cross (x i) (x j)) :=
    Recipe.transport d.2.1 1 i j t (by decide) x r _ _ (.inl rfl) (.inl rfl)
  rw [e,cross,sign] at u
  exact notUnit _ _ u
theorem terminal {d : Spec} (h : suited d) (l : List Nat)
    (within : ∀ i ∈ l, i<d.1) (cover : ∀ i<d.1, i ∈ l)
    {x : MapV R} {u : Grid} {z : R} (r : matchesAt z u x)
    (a : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x) :
    FieldSchedule.check d x=ind (separated l x ∧ accepts z (finish d.2.1 u)) := by
  rw [allEdges h r]
  have e : separated l x ↔ uniqueImages d.1 x :=
    ⟨fun t i m j n => t i (cover i m) j (cover j n),
     fun t i m j n => t i (within i m) j (within j n)⟩
  rw [e]
  have t := alive h x
  unfold FieldSchedule.check Pin.meets DistinctIndex.valid ind hit
  split <;> split <;> grind
end FieldResidual
end
section
-- FieldClear
open Lean.Grind Cuts Sieve Labelled Farey Embeddings Assignments FullMaps DistinctIndex
open Neighbours Recipe Arrange Strings Schedules Signs Polys
open Triples (T Grid X Y D det line singleStep coeff pairStep initial write)
open FieldTriples
open Bans (Groups System bothSigns block prepend)
open FieldBans
open Residual (square equation finish suited incident)
open FieldResidual
open Clear (failed next expand system)
namespace FieldClear
variable {R : Type} [Field R]
theorem stalled (z : R) (l : List Nat) (x : MapV R) :
    ind (separated l x ∧ accepts z failed)=0 := by
  simp [ind,accepts,failed,avoids]
theorem lost {z : R} (l : List Nat) (x : MapV R)
    (u : Grid) (w : T) (s : Bans.System) (e : atX z (D w)=0) :
    ind (separated l x ∧ accepts z (prepend w l u s))=0 := by
  simp [ind,prefixRows,e]
theorem more (d : Spec) (l : List Nat) (i : Nat)
    (fresh : i ∉ l) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l)
    (x : MapV R) (c : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x)
    (v : V R) :
    Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 (writeAt x i v) := by
  unfold Pin.starts
  rw [Signs.old _ _ fresh _ _ _ ma,Signs.old _ _ fresh _ _ _ mb]
  exact c
set_option maxHeartbeats 2000000
theorem translate (d : Spec) (e : suited d) (z : R)
    (tail l : List Nat) (ok : checked d.1 d.2.1 l tail)
    (within : ∀ j ∈ l, j<d.1) (ma : d.2.2.1 ∈ l) (mb : d.2.2.2.1 ∈ l)
    (u : Grid) (x : MapV R) (m : matchesAt z u x)
    (c : Pin.starts (Pin.initial R) d.2.2.1 d.2.2.2.1 x) (bits : List Nat) :
    Strings.run (fun x => x⁻¹) (FieldSchedule.check d) z (plan d.2.1 l tail) x bits =
      ind (separated l x ∧ accepts z (expand d.2.1 l (plan d.2.1 l tail) u bits)) := by
  induction tail generalizing l u x bits with
  | nil =>
    cases bits with
    | nil =>
      have all (i : Nat) (h : i<d.1) : i ∈ l := by
        rw [checked] at ok
        exact _root_.of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr h))
      exact terminal e l within all m c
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
      have advance (v : V R) (w : T) (s : represents z w v) :
          Strings.run (fun x => x⁻¹) (FieldSchedule.check d) z (plan d.2.1 (l++[i]) tail) (writeAt x i v) t =
          ind (separated l x ∧ accepts z (prepend w l u
             (expand d.2.1 (l++[i]) (plan d.2.1 (l++[i]) tail) (write u i w) t))) := by
        rw [appendStep m s l i fresh]
        exact ih _ valid bd (List.mem_append_left _ ma) (List.mem_append_left _ mb)
          _ _ (overwrite m i s) (more d _ _ fresh ma mb x c v) t
      obtain ⟨k,a,b,r⟩ : ∃ k a b, nextRule d.2.1 l i=(k,a,b) := ⟨_,_,_,rfl⟩
      rw [plan,r,Strings.run,expand]
      by_cases f : k=2
      · simp only [next,f,ite_true]
        exact advance _ _ (freeStep (m a) (m b))
      simp only [next,ite_eq_right f]
      by_cases g : cross (x a) (x b)=0
      · rw [ite_eq_left g]
        exact (lost l x _ _ _ ((nonzero (m a) (m b)).mpr g)).symm
      rw [ite_eq_right g,←choice k h z]
      exact advance _ _ (twoStep (m a) (m b) k h g)
theorem distinctBase (a b : Nat) (e : a≠b) :
    separated [a,b] (beginAt R a) := by
  have t : ¬same ((1:R),0) (0,1) := by
    rintro (h|h) <;> apply (Field.zero_ne_one (α:=R)) <;>
      simp only [Cuts.flip,Prod.mk.injEq] at h <;> grind
  have y : ¬same ((0:R),1) (1,0) := fun r => t (Embeddings.symm _ _ r)
  simp [separated,beginAt,Pin.initial,bot,top,Ne.symm e,t,y]
theorem pointwise (d : Spec) (hd : d ∈ sheet)
    (bits : List Nat) (z : R) :
    Strings.run (fun x => x⁻¹) (FieldSchedule.check d) z (guide d) (beginAt R d.2.2.1) bits =
    ind (accepts z (system d bits)) := by
  have ok := List.all_eq_true.mp Schedules.verified d hd
  have good := List.all_eq_true.mp incident d hd
  have t := translate d good z d.2.2.2.2 [d.2.2.1,d.2.2.2.1]
  obtain ⟨n,g,a,b,tail⟩ := d
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,ha,hb,_,ne⟩,c⟩,_⟩ := ok
  have bd : ∀ j ∈ [a,b], j<n := by simp [ha,hb]
  have st : Pin.starts (Pin.initial R) a b (beginAt R a) := by
    simp [Pin.starts,beginAt,Ne.symm ne,same]
  have r := t c bd (by simp) (by simp) _ _ (origin a z) st bits
  rw [and_iff_right (distinctBase a b ne)] at r
  exact r
end FieldClear
end
section
-- FieldBranch
open Lean.Grind Sieve Labelled Polys Atlas Schedules Strings Screens
open FieldBans FieldSchedule FieldClear
open Gate (contribution varying evaluate)
namespace FieldBranch
variable {R : Type} [Field R]
noncomputable def roots (l : List R) (d : Spec) (s : Bans.System) :=
  total (inputs l (guide d)) (fun z => Assignments.ind (accepts z s))
theorem weight_eq (l : List R) (d : Spec) (hd : d ∈ sheet) (bits : List Nat) :
    FieldSchedule.weight l d bits = roots l d (Clear.system d bits) :=
  eq_total _ _ _ (fun z _ => pointwise d hd bits z)
theorem necessary (z : R) (s : Bans.System) (h : accepts z s) :
    possible s=true := by
  apply List.all_eq_true.mpr
  intro row m
  obtain ⟨f,r,nz⟩ := h.2 row m
  exact List.any_eq_true.mpr ⟨f,r,Classical.byContradiction fun u => nz (Screens.zero z f u)⟩
theorem rejected (l : List R) (d : Spec) (hd : d ∈ sheet)
    (bits : List Nat) (h : ¬ possible (Clear.system d bits)) :
    FieldSchedule.weight l d bits=0 := by
  have e (z : R) : Assignments.ind (accepts z (Clear.system d bits))=0 := by
    have n : ¬accepts z (Clear.system d bits) := fun t => h (necessary z _ t)
    simp [Assignments.ind,n]
  simp only [weight_eq l d hd,roots,e,Farey.entries,Int.mul_zero]
theorem root (l : List R) (d : Spec) (s : Bans.System) :
    roots l d s=contribution l (varying d) s := by
  by_cases h : slots (guide d)=0
  · simp only [roots,inputs,h,ite_true,varying,ne_eq,not_true_eq_false,decide_false]
    exact Gate.constantRoot l s
  · rw [roots,inputs,ite_eq_right h,show varying d=true by simp [varying,h]]
    exact Gate.allRoots l s
theorem single (L : List R) (nd : L.Nodup) (full : ∀ x, x ∈ L) (two : (2:R)≠0)
    (d : Spec) (l : List Entry) (m : (d,l) ∈ sheet.zip book) :
    Pin.fixed R d.1 d.2.1 d.2.2.1 d.2.2.2.1 = Gate.evaluate L (varying d) l := by
  have b := Bridge.order d l m
  obtain ⟨r,h,rfl⟩ := Bridge.identify d l m
  have a := (Thirty.member h).1
  have c := List.all_eq_true.mp Schedules.verified d a
  have eq : r=survivors d := by simpa [derive,List.map_map,Function.comp_def] using b
  have k := Prune.omit_zero (codes (guide d)) (FieldSchedule.weight L d)
    (fun bits => possible (Clear.system d bits)) (rejected L d a)
  unfold survivors at eq
  rw [FieldSchedule.certify L nd full two d c,k,← eq]
  have e := eq_total r (FieldSchedule.weight L d)
    (fun bits => contribution L (varying d) (Clear.system d bits))
    (fun bits _ => (weight_eq L d a bits).trans (root _ _ _))
  rw [e]
  simp only [Gate.evaluate,derive,total,List.map_map,Function.comp_def]
end FieldBranch
end
section
-- FieldTwelve
open Lean.Grind Sieve Labelled Polys Atlas Schedules Strings Clear Gate FieldHept
namespace FieldTwelve
variable {R : Type} [Field R]
noncomputable def graphs (R : Type) [Field R] : Rows.Cores :=
  ⟨A R,B R,C R,D R,E R,F R,G R,H R,I R,J R,K R,L R⟩
def last (p : Int) (c : Rows.Cores) := (Rows.rows p c)[2]?.getD (0,0)
set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
theorem fixedA (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    A R=Gate.evaluate l false rowA := by
  let d : Spec := (4,(Computation.decode [101,102,103,112,113,123]),0,1,[2,3])
  have m : (d,rowA) ∈ sheet.zip book := by
    exact .head _
  have h := FieldBranch.single l nd full two d rowA m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedB (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    B R=Gate.evaluate l true rowB := by
  let d : Spec := (6,(Computation.decode [1,102,103,114,115,123,124,135,145]),0,2,[3,4,5,1])
  have m : (d,rowB) ∈ sheet.zip book := by
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowB m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedC (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    C R=Gate.evaluate l false rowC := by
  let d : Spec := (6,(Computation.decode [1,102,104,113,115,124,125,134,135,145]),0,2,[4,5,3,1])
  have m : (d,rowC) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowC m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedD (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    D R=Gate.evaluate l true rowD := by
  let d : Spec := (6,(Computation.decode [101,102,103,112,114,125,134,135,145]),0,1,[2,3,4,5])
  have m : (d,rowD) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowD m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedE (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    E R=Gate.evaluate l false rowE := by
  let d : Spec := (6,(Computation.decode [101,102,105,113,115,124,125,134,135,145]),0,1,[5,2,3,4])
  have m : (d,rowE) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowE m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedF (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    F R=Gate.evaluate l true rowF := by
  let d : Spec := (7,(Computation.decode [101,102,103,112,114,126,135,136,145,146,156]),0,1,[2,3,6,4,5])
  have m : (d,rowF) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowF m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedG (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    G R=Gate.evaluate l true rowG := by
  let d : Spec := (7,(Computation.decode [101,102,103,112,116,126,134,135,145,146,156]),0,1,[2,6,3,4,5])
  have m : (d,rowG) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowG m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedH (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    H R=Gate.evaluate l false rowH := by
  let d : Spec := (7,(Computation.decode [101,102,103,114,115,124,126,135,136,145,146,156]),1,4,[5,6,2,0,3])
  have m : (d,rowH) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowH m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedI (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    I R=Gate.evaluate l true rowI := by
  let d : Spec := (7,(Computation.decode [101,102,103,114,115,124,126,135,136,146,156]),0,1,[2,4,6,3,5])
  have m : (d,rowI) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowI m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedJ (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    J R=Gate.evaluate l true rowJ := by
  let d : Spec := (7,(Computation.decode [101,102,104,112,115,126,134,135,136,145,146,156]),0,1,[2,4,5,6,3])
  have m : (d,rowJ) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowJ m
  have f : varying d = true := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedK (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    K R=Gate.evaluate l false rowK := by
  let d : Spec := (7,(Computation.decode [101,102,104,113,115,124,126,135,136,145,146,156]),0,2,[4,6,5,1,3])
  have m : (d,rowK) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowK m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem fixedL (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    L R=Gate.evaluate l false rowL := by
  let d : Spec := (7,(Computation.decode [101,102,106,113,116,124,126,135,136,145,146,156]),0,1,[6,2,3,4,5])
  have m : (d,rowL) ∈ sheet.zip book := by
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    apply List.Mem.tail
    exact .head _
  have h := FieldBranch.single l nd full two d rowL m
  have f : varying d = false := by unfold d;decide +kernel
  rw [f] at h
  exact h
theorem twelve (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l) (two : (2:R)≠0) :
    graphs R=Ledger.values l := by
  rw [graphs,Ledger.values,Rows.Cores.mk.injEq]
  exact ⟨fixedA l nd full two,fixedB l nd full two,
    fixedC l nd full two,fixedD l nd full two,
    fixedE l nd full two,fixedF l nd full two,
    fixedG l nd full two,fixedH l nd full two,
    fixedI l nd full two,fixedJ l nd full two,
    fixedK l nd full two,fixedL l nd full two⟩
theorem row (R : Type) [Field R] (p : Int) :
    (seven R p false,seven R p true) = last p (graphs R) := by
  simp only [last,Rows.rows,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD,
    seven,SevenTable.mainTerm,graphs,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq]
  constructor <;> grind
end FieldTwelve
end
section
-- FieldSeven
open Lean.Grind FieldWords FieldTwelve ProductCuts
open scoped Classical
namespace FieldSeven
variable {R : Type} [Field R]
noncomputable def red (R : Type) [Field R] (q p : Nat) : Int :=
  56*(q:Int)^3-658*(q:Int)^2+3808*q-8876
    -56*Roots.chi (-1:R)-28*Roots.chi (2:R)-98*Roots.chi (-7:R)
    -56*(Roots.chi (5:R)+Roots.chi (-3:R))+98*(if p=7 then 1 else 0)
noncomputable def obstructed (R : Type) [Field R] (q p : Nat) : Int :=
  406*(q:Int)^3-7924*(q:Int)^2+57414*q-151102
    -980*Roots.chi (-1:R)-476*Roots.chi (2:R)-1806*Roots.chi (-7:R)
    -1064*(Roots.chi (5:R)+Roots.chi (-3:R))+2058*(if p=7 then 1 else 0)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (p : Nat) [IsCharP R p] (big : 7≤p) :
    (((sol l 7).filter rr).length:Int)=red R l.length p ∧
    (((sol (alphabet l) 7).filter oc).length:Int)=obstructed R l.length p := by
  obtain ⟨two,three,five,delta⟩ := Extension.characteristics R p big
  obtain ⟨a,b⟩ := FieldHept.from_words l nd full p big
  rw [a,b,← Prod.mk.injEq,row,twelve l nd full two,last,
    Ledger.closed l nd full two three five,Rows.collect]
  simp only [delta,red,obstructed]
  rfl
end FieldSeven
end
section
-- FieldTests
open Lean.Grind Polys Atlas Gate
open scoped Classical
namespace FieldTests
variable {R : Type} [Field R]
theorem quadratic (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (two : (2:R)≠0) (a b c : R) (nz : a≠0) :
    ((l.filter (fun x => decide (a*x*x+b*x+c=0))).length:Int) =
      1+Roots.chi (b*b-4*a*c) := by
  have k := Field.mul_inv_cancel nz
  have m : a⁻¹≠0 := by
    intro e
    have t : (0:R)≠1 := Field.zero_ne_one
    grind
  have h (x : R) : a*x*x+b*x+c=0 ↔ x*x+(a⁻¹*b)*x+a⁻¹*c=0 := by
    constructor
    · intro e
      have := congrArg (fun y => a⁻¹*y) e
      grind
    · intro e
      have := congrArg (fun y => a*y) e
      grind
  simp only [h]
  exact Roots.quadratic l nd full two _ _ a⁻¹ _ m (by grind)
theorem constant (p : Nat) [NeZero p] [IsCharP R p] (f : P) :
    atX (0:R) f=0 ↔ atX (0:Fin p) f=0 := by
  cases f with
  | nil => exact iff_of_true rfl rfl
  | cons a t =>
    simp only [atX,Semiring.zero_mul,Semiring.add_zero,IsCharP.intCast_eq_zero_iff p]
theorem fixed (p : Nat) [NeZero p] [IsCharP R p] (s : Bans.System) :
    Gate.test (0:R) s ↔ Gate.test (0:Fin p) s := by
  simp only [Gate.test,vanishing,permits,Gate.nonzero,ne_eq,constant (R:=R) p]
theorem strings : rowK.map Prod.fst=[[0,0,1,0,0],[1,1,0,0,1]] := rfl
theorem two_pass (x y : Bans.System) (d : Prop) [Decidable d]
    (h : Assignments.ind (Gate.test (0:R) x)+Assignments.ind (Gate.test (0:R) y) =
      2*(if d then 1 else 0)) :
    (Gate.test (0:R) x ↔ d) ∧ (Gate.test (0:R) y ↔ d) := by
  unfold Assignments.ind at h
  split at h <;> split at h <;> split at h <;> grind
theorem fixedK (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (p : Nat) [NeZero p] [IsCharP R p] (big : 7≤p) :
    ∀ r ∈ rowK, (Gate.test (0:R) r.2 ↔ Gate.test (0:Fin p) r.2) ∧
      (Gate.test (0:R) r.2 ↔ p=7) := by
  obtain ⟨two,three,five,delta⟩ := Extension.characteristics R p big
  have e := congrArg Rows.Cores.k (Ledger.closed l nd full two three five)
  change Gate.evaluate l false rowK=2*(if (7:R)=0 then 1 else 0) at e
  simp only [delta] at e
  have pair : ∃ a b, rowK=[a,b] := ⟨rowK[0],rowK[1],rfl⟩
  obtain ⟨a,b,f⟩ := pair
  rw [f] at e ⊢
  simp only [Gate.evaluate,Sieve.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Gate.contribution,Bool.false_eq_true,ite_false] at e
  have t := two_pass (R:=R) a.2 b.2 (p=7) e
  intro r m
  refine ⟨fixed (R:=R) p r.2,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact t.1
  · exact t.2
end FieldTests
end
section
-- Corollary
open Lean.Grind FieldWords ProductCuts
open scoped Classical
namespace Corollary
variable {R : Type} [Field R]
theorem original (l : List R) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (p : Nat) [IsCharP R p] (big : 7≤p) :
    (((sol l 5).filter rr).length:Int)=20*(l.length:Int)-50 ∧
    (((sol (alphabet l) 5).filter oc).length:Int)=30*(l.length:Int)-140 ∧
    (((sol l 6).filter rr).length:Int) =
      38*(l.length:Int)^2-255*l.length+608+6*Roots.chi (-7:R) ∧
    (((sol (alphabet l) 6).filter oc).length:Int) =
      161*(l.length:Int)^2-1740*l.length+4994+54*Roots.chi (-7:R) ∧
    (((sol l 7).filter rr).length:Int) =
      56*(l.length:Int)^3-658*(l.length:Int)^2+3808*l.length-8876
        -56*Roots.chi (-1:R)-28*Roots.chi (2:R)-98*Roots.chi (-7:R)
        -56*(Roots.chi (5:R)+Roots.chi (-3:R))+98*(if p=7 then 1 else 0) ∧
    (((sol (alphabet l) 7).filter oc).length:Int) =
      406*(l.length:Int)^3-7924*(l.length:Int)^2+57414*l.length-151102
        -980*Roots.chi (-1:R)-476*Roots.chi (2:R)-1806*Roots.chi (-7:R)
        -1064*(Roots.chi (5:R)+Roots.chi (-3:R))+2058*(if p=7 then 1 else 0) := by
  obtain ⟨two,three,_,_⟩ := Extension.characteristics R p big
  obtain ⟨a,b⟩ := FieldFactors.pentagon l nd full two three
  obtain ⟨c,d⟩ := FieldSix.original l nd full p big
  exact ⟨a,b,c,d,FieldSeven.original l nd full p big⟩
end Corollary
end
