module
public import Std
@[expose] public section
open Lean.Grind
open scoped Classical
namespace Labelled
end Labelled
section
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
def turn (w : List R) (rev : Bool) (k : Nat) :=
  let u := if rev then w.reverse else w
  u.drop k ++ u.take k
def reducible (w : List R) : Prop :=
  ∃ (rev : Bool) (k : Nat) (a b : List R) (u v x y : R), a ≠ [] ∧ b ≠ [] ∧
    turn w rev k = (u+y) :: (a ++ (v+x) :: b) ∧ solution (x :: (b ++ [y]))
def cut (w : List R) (rev : Bool) (k r : Nat) :=
  1 ≤ r ∧ r+3 ≤ w.length ∧ sign (K ((turn w rev k).drop (w.length-r)))
end Cuts
end
section
namespace Cuts
open scoped Fin.IntCast
def red (m : Nat) [NeZero m] (w : List Int) := w.map (fun x => (IntCast.intCast x : Fin m))
end Cuts
end
section
namespace Sieve
variable {α : Type}
def total (l : List α) (f : α → Int) := (l.map f).sum
def hit (b : Bool) : Int := if b then 1 else 0
end Sieve
end
section
open Sieve
namespace Mixing
variable {X : Type}
def walks (N : X → List X) (e : X → X → Bool) (y : X) : Nat → X → Int
  | 0 => fun x => hit (e x y)
  | k+1 => fun x => total (N x) (walks N e y k)
end Mixing
end
section
open Cuts
namespace Strata
open scoped Fin.IntCast
variable {X Y : Type}
variable {p : Nat} [NeZero p]
def cart (l : List X) (r : List Y) :=
  l.flatMap (fun a => r.map (fun b => (a,b)))
def words (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | n+1 => (cart (List.finRange m) (words m n)).map (fun a => a.1::a.2)
noncomputable def solutions (m n : Nat) [NeZero m] :=
  (words m n).filter (fun w => decide (solution w))
def integral (w : List (Fin p)) : List Int := w.map (fun a => (a.val : Int))
def splitWord (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  (red 2 (integral w),red p (integral w))
noncomputable def rr (w : List (Fin p)) := decide (reducible w)
noncomputable def oc (p : Nat) [NeZero p] (w : List (Fin (2*p))) :=
  rr (splitWord p w).1 && rr (splitWord p w).2 && !rr w
end Strata
end
section
namespace Residues
def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p
end Residues
end
section
open Strata Cuts
namespace Completion
variable {R : Type} [CommRing R]
variable {p : Nat} [NeZero p]
def wrap (b : List R) : List R :=
  let t := M b
  (-(t.a*t.b)) :: (b++[t.a*t.c])
def accept (b : List (Fin p)) := decide (K b = 1 ∨ K b = -1)
def middles (p : Nat) [NeZero p] (k : Nat) := (words p k).filter accept
end Completion
end
section
namespace Masks
abbrev D := Nat × Nat
def pack (f : D → Bool) : List D → Nat
  | [] => 0
  | d::ds => 2*pack f ds + (if f d then 1 else 0)
end Masks
end
section
namespace PrismCount
noncomputable def character (p : Nat) [NeZero p] : Int :=
  if (-7:Fin p)=0 then 0 else if ∃ x : Fin p, x*x= -7 then 1 else -1
end PrismCount
end
section
namespace SevenWords
variable {p : Nat} [NeZero p]
noncomputable def chi (x : Fin p) : Int :=
  if x=0 then 0 else if ∃ y : Fin p, y*y=x then 1 else -1
end SevenWords
end
section
namespace Totals
variable {R : Type} [Field R]
noncomputable def alphabet (l : List R) (n : Nat) : List (List R) :=
  Nat.rec (motive := fun _ => List (List R)) [[]] (fun _ a => l.flatMap (fun x => a.map (x :: ·))) n
end Totals
end
namespace Arcs
end Arcs
section
-- DirectProfile
open Lean.Grind Cuts Arcs Strata Masks
open scoped Classical
namespace DirectProfile
def tests (n : Nat) : List D :=
  (List.range (n-3)).flatMap fun k => (List.range n).map fun i => (i,k+1)
theorem tested (n : Nat) (d : D) :
    d ∈ tests n ↔ d.1<n ∧ 1≤d.2 ∧ d.2+3≤n := by sorry
def ending (n i r : Nat) := if i+r≤n then i+r else i+r-n
variable {R : Type} [CommRing R]
def slice (w : List R) (i r : Nat) := ((w++w).drop i).take r
omit [CommRing R] in
theorem suffix_eq (w : List R) (i r : Nat) (a : i<w.length) (b : r≤w.length) :
    slice w i r = (turn w false (ending w.length i r)).drop (w.length-r) := by sorry
noncomputable def test (w : List R) (d : D) := decide (sign (K (slice w d.1 d.2)))
noncomputable def mask (n : Nat) (w : List R) := pack (test w) (tests n)
theorem bit (n : Nat) (w : List R) (len : w.length=n) (d : D) (m : d ∈ tests n) :
    test w d=true ↔ cut w false (ending n d.1 d.2) d.2 := by sorry
theorem exact_mask (n : Nat) (w : List R) (len : w.length=n) (sol : solution w) :
    mask n w≠0 ↔ reducible w := by sorry
end DirectProfile
end
section
-- FullProfile
open Lean.Grind Cuts Arcs Strata Masks DirectProfile Completion
open scoped Classical
namespace FullProfile
theorem two_bits (x y : Nat) (a b : Bool) :
    let u := 2*x + (if a then 1 else 0)
    let v := 2*y + (if b then 1 else 0)
    (u &&& v) = 2*(x &&& y)+(if a && b then 1 else 0) := by sorry
theorem packed (ds : List D) (f g : D → Bool) :
    pack (fun d => f d && g d) ds=pack f ds &&& pack g ds := by sorry
variable {p : Nat} [NeZero p]
theorem common (odd : p%2=1) (n : Nat) (w : List (Fin (2*p))) (len : w.length=n) :
    mask n w=mask n (splitWord p w).1 &&& mask n (splitWord p w).2 := by sorry
noncomputable def brute (p : Nat) [NeZero p] (n : Nat) :=
  (solutions p n).map (mask n)
noncomputable def byMiddle (p : Nat) [NeZero p] (k : Nat) :=
  (middles p k).map (fun b => mask (k+2) (wrap b))
theorem completed (p : Nat) [NeZero p] (k : Nat) :
    (byMiddle p k).Perm (brute p (k+2)) := by sorry
def joint (q : Nat × Nat) := (q.1 &&& q.2)
def blocked (q : Nat × Nat) := (q.1 != 0) && (q.2 != 0) && (joint q == 0)
theorem cart_perm {x y u v : List Nat} (a : x.Perm y) (b : u.Perm v) :
    (cart x u).Perm (cart y v) := by sorry
noncomputable def pair (p : Nat) [NeZero p] (n : Nat)
    (q : List (Fin 2) × List (Fin p)) := (@mask (Fin 2) (@Lean.Grind.Fin.instCommRingFinOfNeZeroNat 2 Strata.splitWord._proof_1) n q.1,mask n q.2)
theorem pair_cart {A B : Type} (x : List A) (y : List B) (f : A → Nat) (g : B → Nat) :
    (cart x y).map (fun a => (f a.1,g a.2))=cart (x.map f) (y.map g) := by sorry
theorem pairing (odd : p%2=1) (k : Nat) :
    ((solutions (2*p) (k+2)).map (fun w => pair p (k+2) (splitWord p w))).Perm
    (cart (byMiddle 2 k) (byMiddle p k)) := by sorry
theorem combined (odd : p%2=1) (k : Nat) :
    ((cart (byMiddle 2 k) (byMiddle p k)).map joint).Perm (brute (2*p) (k+2)) := by sorry
theorem histogram (odd : p%2=1) (k i : Nat) :
    ((cart (byMiddle 2 k) (byMiddle p k)).map joint).count i=(byMiddle (2*p) k).count i ∧
    (byMiddle (2*p) k).count i=(brute (2*p) (k+2)).count i := by sorry
end FullProfile
end
section
-- DirectCounts
open Lean.Grind Cuts Strata DirectProfile FullProfile
open scoped Classical
namespace DirectCounts
variable {p : Nat} [NeZero p]
theorem recognized (n : Nat) (w : List (Fin p)) (m : w ∈ solutions p n) :
    (mask n w != 0)=rr w := by sorry
theorem paired (odd : p%2=1) (n : Nat) (w : List (Fin (2*p))) (m : w ∈ solutions (2*p) n) :
    blocked (pair p n (splitWord p w))=oc p w := by sorry
theorem red (p : Nat) [NeZero p] (k : Nat) :
    ((byMiddle p k).filter (fun b => b != 0)).length=((solutions p (k+2)).filter rr).length := by sorry
theorem blocked_count (odd : p%2=1) (k : Nat) :
    ((cart (byMiddle 2 k) (byMiddle p k)).filter blocked).length=
    ((solutions (2*p) (k+2)).filter (oc p)).length := by sorry
theorem irred_count (odd : p%2=1) (k : Nat) :
    ((cart (byMiddle 2 k) (byMiddle p k)).filter (fun q => joint q == 0)).length=
    ((solutions (2*p) (k+2)).filter (fun w => !rr w)).length := by sorry
theorem column (odd : p%2=1) (n : Nat) (ge : 5≤n) :
    ((solutions (2*p) n).filter (fun w => !rr w)).length=
    (solutions 2 n).length*((solutions p n).length-((solutions p n).filter rr).length)+
    ((solutions (2*p) n).filter (oc p)).length := by sorry
abbrev Values := Nat × Nat × Nat × Nat × Nat
noncomputable def observed (p : Nat) [NeZero p] (n : Nat) : Values :=
  ((@solutions 2 n Strata.splitWord._proof_1).length,(solutions p n).length,((solutions p n).filter rr).length,
   ((@solutions (2*p) n (Strata.oc._proof_1 p)).filter (oc p)).length,((@solutions (2*p) n (Strata.oc._proof_1 p)).filter (fun w => !(@rr (2*p) (Strata.oc._proof_1 p) w))).length)
def classify (A B : List Nat) : Values :=
  (A.length,B.length,(B.filter (fun b => b != 0)).length,
    ((cart A B).filter blocked).length,((cart A B).filter (fun q => joint q == 0)).length)
theorem direct (odd : p%2=1) (k : Nat) :
    classify (byMiddle 2 k) (byMiddle p k)=observed p (k+2) := by sorry
end DirectCounts
end
section
-- PrefixCheck
open Lean.Grind Cuts Strata Residues Completion
namespace PrefixCheck
variable {R : Type} [CommRing R]
theorem last {z : List R} (h : z≠[]) : (M z).c=K z.dropLast := by sorry
theorem extend {z : List R} (h : z≠[]) (x : R) :
    K (z++[x])=K z*x-K z.dropLast := by sorry
theorem output (z : List R) (x : R) :
    wrap (z++[x])=(K (z++[x]).tail*K (z++[x]))::((z++[x])++[K z*K (z++[x])]) := by sorry
theorem identity (w : List R) : solution w ↔
    (M w).b=0 ∧ (M w).c=0 ∧ (M w).a=(M w).d ∧ sign (M w).a := by sorry
variable {p : Nat} [NeZero p]
theorem prefixes (p : Nat) (k : Nat) :
    ((cart (words p k) (List.finRange p)).map (fun a => a.1++[a.2])).Perm (words p (k+1)) := by sorry
def admissible (z : List (Fin p)) (x : Fin p) := accept (z++[x])
open scoped Classical
noncomputable def inverse (a : Fin p) : Fin p :=
  if h : ∃ b, a*b=1 then Classical.choose h else 0
noncomputable def options (_hp : prime p) (z : List (Fin p)) :=
  if K z=0 then (List.finRange p).filter (admissible z)
  else [(K z.dropLast+1)*inverse (K z),(K z.dropLast-1)*inverse (K z)]
theorem choices (hp : prime p) (odd : p%2=1) (z : List (Fin p)) (h : z≠[]) :
    (options hp z).Perm ((List.finRange p).filter (admissible z)) := by sorry
noncomputable def fast (hp : prime p) (k : Nat) :=
  (words p k).flatMap (fun z => (options hp z).map (fun x => z++[x]))
theorem runs (hp : prime p) (odd : p%2=1) (k : Nat) (pos : 1≤k) :
    (fast hp k).Perm (middles p (k+1)) := by sorry
theorem complete (hp : prime p) (odd : p%2=1) (k : Nat) (pos : 1≤k) :
    ((fast hp k).map wrap).Perm (solutions p (k+3)) := by sorry
end PrefixCheck
end
section
-- DirectTotals
open Lean.Grind Cuts Strata Residues DirectCounts
namespace DirectTotals
variable {p : Nat} [NeZero p]
theorem list_eq (p k : Nat) :
    words p k=Totals.alphabet (List.finRange p) k := by sorry
theorem sizes (hp : prime p) (odd : p%2=1) :
    ((solutions p 5).length:Int)=2*(p:Int)^2+2 ∧
    ((solutions p 6).length:Int)=2*(p:Int)^3+(p:Int)^2-2 ∧
    ((solutions p 7).length:Int)=2*(p:Int)^4+2*(p:Int)^2+2 := by sorry
theorem binary :
    (solutions 2 5).length=5 ∧ (solutions 2 6).length=11 ∧ (solutions 2 7).length=21 := by sorry
def columns (b : Nat) (t r o : Int) : Values :=
  (b,t.toNat,r.toNat,o.toNat,b*(t.toNat-r.toNat)+o.toNat)
theorem join (odd : p%2=1) (n : Nat) (ge : 5≤n) (b : Nat) (t r o : Int)
    (hb : (solutions 2 n).length=b) (ht : ((solutions p n).length:Int)=t)
    (hr : (((solutions p n).filter rr).length:Int)=r)
    (ho : (((solutions (2*p) n).filter (oc p)).length:Int)=o) :
    observed p n=columns b t r o := by sorry
end DirectTotals
end
section
-- EvalRows
open Lean.Grind Cuts Strata Residues DirectCounts DirectTotals
namespace EvalRows
variable {p : Nat} [NeZero p]
def residue (p : Nat) [NeZero p] (x : Fin p) : Int :=
  if x=0 then 0 else if (List.finRange p).any (fun y => y*y==x) then 1 else -1
theorem chi (x : Fin p) : SevenWords.chi x=residue p x := by sorry
theorem character : PrismCount.character p=residue p (-7) := by sorry
def red (p : Nat) [NeZero p] : Int :=
  56*(p:Int)^3-658*(p:Int)^2+3808*p-8876
    -56*residue p (-1:Fin p)-28*residue p (2:Fin p)-98*residue p (-7:Fin p)
    -56*(residue p (5:Fin p)+residue p (-3:Fin p))+98*(if p=7 then 1 else 0)
def obstructed (p : Nat) [NeZero p] : Int :=
  406*(p:Int)^3-7924*(p:Int)^2+57414*p-151102
    -980*residue p (-1:Fin p)-476*residue p (2:Fin p)-1806*residue p (-7:Fin p)
    -1064*(residue p (5:Fin p)+residue p (-3:Fin p))+2058*(if p=7 then 1 else 0)
def computed (p : Nat) [NeZero p] (n : Nat) : Values :=
  if n=5 then
    let a : Int := if p=3 then 2 else 0
    columns 5 (2*(p:Int)^2+2) (20*(p:Int)-50+5*a) (30*(p:Int)-140+25*a)
  else if n=6 then
    columns 11 (2*(p:Int)^3+(p:Int)^2-2)
      (if p=3 then 61 else if p=5 then 265 else 38*(p:Int)^2-255*p+608+6*residue p (-7))
      (if p=3 then 3 else if p=5 then 133 else 161*(p:Int)^2-1740*p+4994+54*residue p (-7))
  else columns 21 (2*(p:Int)^4+2*(p:Int)^2+2)
    (if p=3 then 182 else if p=5 then 1302 else red p)
    (if p=3 then 0 else if p=5 then 406 else obstructed p)
theorem evaluated (hp : prime p) (odd : p%2=1) (n : Nat) (a : 5≤n) (b : n≤7) :
    observed p n=computed p n := by sorry
end EvalRows
end
section
-- AllRows
open Strata Residues DirectCounts
namespace AllRows
abbrev Row := Nat × Nat × Values × Nat
def rows : List Row :=
  [
    (5,3,(5,20,20,0,0),2),
    (5,5,(5,52,50,10,20),2),
    (5,7,(5,100,90,70,120),1),
    (5,11,(5,244,170,190,560),1),
    (5,13,(5,340,210,250,900),1),
    (5,17,(5,580,290,370,1820),1),
    (5,19,(5,724,330,430,2400),1),
    (5,23,(5,1060,410,550,3800),1),
    (6,3,(11,61,61,3,3),2),
    (6,5,(11,273,265,133,221),1),
    (6,7,(11,733,685,703,1231),1),
    (6,11,(11,2781,2407,5389,9503),1),
    (6,13,(11,4561,3709,9529,18901),0),
    (6,17,(11,10113,7249,21889,53393),0),
    (6,19,(11,14077,9475,30001,80623),0),
    (6,23,(11,24861,14851,50197,160307),0),
    (7,3,(21,182,182,0,0),2),
    (7,5,(21,1302,1302,406,406),1),
    (7,7,(21,4902,4872,4340,4970),0),
    (7,11,(21,29526,27916,61684,95494),0),
    (7,13,(21,57462,52528,149408,253022),0),
    (7,17,(21,167622,140952,532056,1092126),0),
    (7,19,(21,261366,210112,865088,1941422),0),
    (7,23,(21,560742,412020,1918252,5041414),0)]
def mode (n p : Nat) : Nat :=
  if (2*p)^(n-2) ≤ 300000 then (if (2*p)^n ≤ 300000 then 2 else 1) else 0
def primeTest (p : Nat) : Bool :=
  decide (2≤p) && (List.range (p+1)).all (fun d => decide (d∣p → d=1 ∨ d=p))
theorem prime_ok (p : Nat) : primeTest p=true ↔ prime p := by sorry
def eligible := (List.range 24).filter (fun p => primeTest p && decide (p%2=1))
def ok (r : Row) : Bool :=
  if h : r.2.1=0 then false else
    letI : NeZero r.2.1:=⟨h⟩
    decide (EvalRows.computed r.2.1 r.1=r.2.2.1 ∧ mode r.1 r.2.1=r.2.2.2)
theorem verified : rows.all ok=true ∧ rows.map (fun r => (r.1,r.2.1))=cart [5,6,7] eligible ∧
    rows.length=24 ∧ (rows.map (fun r => (r.1,r.2.1))).eraseDups.length=24 := by sorry
theorem entry {p : Nat} [NeZero p] (hp : prime p) (odd : p%2=1) (lim : p≤23)
    (n : Nat) (lo : 5≤n) (hi : n≤7) :
    (n,p,observed p n,mode n p) ∈ rows := by sorry
end AllRows
end
section
-- DirectTable
open Lean.Grind Cuts Strata Residues Completion DirectProfile FullProfile DirectCounts AllRows
namespace DirectTable
theorem original :
    rows.all ok=true ∧ rows.map (fun r => (r.1,r.2.1))=cart [5,6,7] eligible ∧
    rows.length=24 ∧ (rows.map (fun r => (r.1,r.2.1))).eraseDups.length=24 ∧
    (∀ (m : Nat) [NeZero m] (w : List (Fin m)), solution w ↔
      (M w).b=0 ∧ (M w).c=0 ∧ (M w).a=(M w).d ∧ sign (M w).a) ∧
    (∀ (m : Nat) [NeZero m] (z : List (Fin m)) (x : Fin m),
      wrap (z++[x])=(K (z++[x]).tail*K (z++[x]))::((z++[x])++[K z*K (z++[x])])) ∧
    ∀ (p : Nat) [NeZero p] (hp : prime p), p%2=1 → p≤23 →
      ∀ k : Nat, 2≤k → k≤4 →
      let A := byMiddle 2 (k+1)
      let B := (PrefixCheck.fast hp k).map (fun z => mask (k+3) (wrap z))
      ((PrefixCheck.fast hp k).map wrap).Perm (solutions p (k+3)) ∧
      classify A B=observed p (k+3) ∧
      (k+3,p,classify A B,mode (k+3) p) ∈ rows ∧
      ∀ i : Nat, ((cart A B).map joint).count i=(byMiddle (2*p) (k+1)).count i ∧
        (byMiddle (2*p) (k+1)).count i=(brute (2*p) (k+3)).count i := by sorry
end DirectTable
end
