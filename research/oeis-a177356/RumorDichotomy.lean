import Std

/-!
# Binary rumor sequences and dyadic representations

This is a partial result, with no bound on the starting offset. It is
independent of the finite calculation in Rumor1024.lean. Run this file
on its own with Lean 4.33.1. The definition of rumorSeq is the one in
the Left to Solve statement by @bear20252026, statements/oeis-a177356.lean.

Suppose a binary trajectory never reaches zero. At arbitrarily large
offsets n, at least one of the following alternatives must occur.

* Some x with 2 ≤ x < n has a unique representation of x/2^n as a sum
  of distinct i/2^i that does not eventually use every index. That
  representation uses infinitely many terms, so no finite sum works.
* The number 1/2^n admits continuum many representations by such sums.

The formal statement uses integer residual paths, avoiding real arithmetic.
For digits d_i in {0,1} the corresponding residuals satisfy
  2 u_k = u_(k+1) + (n+k+1) d_(n+k+1).
Dividing by 2^(n+k+1) and telescoping gives the expansion since
u_k ≤ n+k+2. Conversely the unused tail of any expansion, multiplied
by 2^(n+k), is an integer by subtraction of the prefix. Its maximum is
n+k+2, the sum of the entire tail after scaling. Strict inequality at
every step is exactly the condition that infinitely many digits are zero.
The digits and the paths determine each other. For x < n and n ≥ 3,
indices at most n cannot occur since their individual weights exceed
x/2^n. These facts explain how to read the formal residual statements.

The key is that the value 1 permits an independent choice of reflection
while all values ≥ 2 force uniqueness among paths with strict bounds.
-/

namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

open OMA.S_oeis_a177356
namespace BinaryRumor

def Edge (m x y : Nat) : Prop := 2*x = y ∨ 2*x = m+y

structure Expansion (n x : Nat) (u : Nat → Nat) : Prop where
  start : u 0 = x
  bound : ∀ k, u k < n+k+2
  step : ∀ k, Edge (n+k+1) (u k) (u (k+1))

def UniqueInfinite (n x : Nat) : Prop :=
  ∃ u, Expansion n x u ∧ (∀ k, u k ≠ 0) ∧ ∀ v, Expansion n x v → v = u

def Many (n x : Nat) : Prop :=
  ∃ F : (Nat → Bool) → (Nat → Nat),
    (∀ f, Expansion n x (F f)) ∧ (∀ f g, F f = F g → f = g)

theorem next_edge {m x : Nat} (h : x < m) :
    Edge (m+1) x ((2*x)%(m+1)) := by
  unfold Edge
  by_cases c : 2*x < m+1
  · exact Or.inl (Nat.mod_eq_of_lt c).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ 2*x),
        Nat.mod_eq_of_lt (by omega : 2*x-(m+1) < m+1)]
    omega

theorem tail_unique {n : Nat} {u : Nat → Nat} (hlo : ∀ k, 2 ≤ u k)
    (hhi : ∀ k, u k < n+k) (he : ∀ k, Edge (n+k+1) (u k) (u (k+1))) :
    UniqueInfinite n (u 0) := by
  refine ⟨u, ⟨rfl, fun k => by have := hhi k; omega, he⟩, fun k => by have := hlo k; omega, ?_⟩
  intro v hv
  funext k
  induction k with
  | zero => exact hv.start
  | succ k ih =>
    have a := hv.step k
    have b := he k
    have c := hv.bound (k+1)
    have d := hlo (k+1)
    have e := hhi (k+1)
    unfold Edge at a b
    omega

def flip (m x : Nat) (t : Bool) := if t then m+2-x else x

theorem reflect_edge {m x y : Nat} (_hx : 0 < x) (hX : x < m)
    (_hy : 0 < y) (hY : y < m+1) (h : Edge (m+1) x y)
    (s t : Bool) (st : y ≠ 1 → t = s) :
    Edge (m+1) (flip m x s) (flip (m+1) y t) := by
  unfold Edge at *
  cases s <;> cases t <;> simp [flip] at * <;> omega

def visits (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if u (k+1) = 1 then visits u k + 1 else visits u k

def side (u : Nat → Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if u (k+1) = 1 then f (visits u k) else side u f k

def path (n : Nat) (u : Nat → Nat) (f : Nat → Bool) (k : Nat) :=
  flip (n+k) (u k) (side u f k)

theorem path_good {n : Nat} {u : Nat → Nat} (hlo : ∀ k, 0 < u k)
    (hhi : ∀ k, u k < n+k) (he : ∀ k, Edge (n+k+1) (u k) (u (k+1))) (f) :
    Expansion n (u 0) (path n u f) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k
    have := hlo k
    have := hhi k
    unfold path flip
    split <;> omega
  · intro k
    apply reflect_edge (hlo k) (hhi k) (hlo (k+1)) (hhi (k+1)) (he k)
    intro h
    simp [side,h]

theorem get_visit {u : Nat → Nat} (hu : ∀ j, ∃ k ≥ j, u (k+1) = 1) (i : Nat) :
    ∃ k, u (k+1) = 1 ∧ visits u k = i := by
  have seek : ∀ j, ∃ k, u (k+1) = 1 ∧ visits u k = visits u j := by
    intro j
    obtain ⟨k,hk,h⟩ := hu j
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hu hk
    induction d generalizing j with
    | zero => exact ⟨j,h,rfl⟩
    | succ d ih =>
      by_cases e : u (j+1) = 1
      · exact ⟨j,e,rfl⟩
      · obtain ⟨k,a,b⟩ := ih (j+1) (by rw [show j+1+d = j+d.succ by omega]; exact h)
        exact ⟨k,a,by rw [b,visits,if_neg e]⟩
  induction i with
  | zero => exact seek 0
  | succ i ih =>
    obtain ⟨j,hj,hv⟩ := ih
    obtain ⟨k,hk,h⟩ := seek (j+1)
    exact ⟨k,hk,by rw [h,visits,if_pos hj,hv]⟩

theorem tail_many {n : Nat} {u : Nat → Nat} (hlo : ∀ k, 0 < u k)
    (hhi : ∀ k, u k < n+k) (he : ∀ k, Edge (n+k+1) (u k) (u (k+1)))
    (hu : ∀ j, ∃ k ≥ j, u (k+1) = 1) : Many n (u 0) := by
  refine ⟨path n u, path_good hlo hhi he, ?_⟩
  intro f g h
  funext i
  obtain ⟨k,hk,hv⟩ := get_visit hu i
  have h' := congrFun h (k+1)
  simp only [path,side,hv,hk,flip] at h'
  cases a : f i <;> cases b : g i <;> simp [a,b] at h' ⊢ <;> omega

theorem upper {n z : Nat} (i : Nat) (hi : 0 < i) : rumorSeq 2 n z i < n+i := by
  cases i with
  | zero => omega
  | succ i =>
    rw [rumorSeq, Nat.add_comm (i+1)]
    exact Nat.mod_lt _ (by omega)

theorem edgeAt {n z : Nat} (i : Nat) (hi : 0 < i) :
    Edge (n+i+1) (rumorSeq 2 n z i) (rumorSeq 2 n z (i+1)) := by
  rw [rumorSeq]
  rw [show i+1+n=n+i+1 by omega]
  exact next_edge (upper i hi)

theorem dichotomy {n z : Nat} (hs : ∀ i, rumorSeq 2 n z i ≠ 0) :
    (∀ L, ∃ m ≥ L, ∃ x, 2 ≤ x ∧ x < m ∧ UniqueInfinite m x) ∨
    (∀ L, ∃ m ≥ L, Many m 1) := by
  let u := rumorSeq 2 n z
  by_cases h : ∀ j, ∃ i ≥ j, u i = 1
  · right
    intro L
    obtain ⟨i,hi,he⟩ := h (L+3)
    refine ⟨n+i, by omega, ?_⟩
    rw [← he]
    apply tail_many (u:=fun k => u (i+k))
    · intro k; exact Nat.pos_of_ne_zero (hs (i+k))
    · intro k; rw [Nat.add_assoc n i k]; exact upper (i+k) (by omega)
    · intro k
      rw [Nat.add_assoc n i k, ← Nat.add_assoc i k 1]
      exact edgeAt (i+k) (by omega)
    · intro j
      obtain ⟨t,ht,hv⟩ := h (i+j+1)
      exact ⟨t-(i+1), by omega, by simpa only [show i+(t-(i+1)+1)=t by omega] using hv⟩
  · left
    obtain ⟨j,hj⟩ := Classical.not_forall.mp h
    intro L
    let i := j+L+3
    refine ⟨n+i, by omega, u i, ?_, upper i (by omega), ?_⟩
    · have h0 : u i ≠ 0 := hs i
      have h1 : u i ≠ 1 := fun e => hj ⟨i,by omega,e⟩
      omega
    apply tail_unique (u:=fun k => u (i+k))
    · intro k
      have h0 : u (i+k) ≠ 0 := hs (i+k)
      have h1 : u (i+k) ≠ 1 := fun e => hj ⟨i+k,by omega,e⟩
      omega
    · intro k; rw [Nat.add_assoc n i k]; exact upper (i+k) (by omega)
    · intro k
      rw [Nat.add_assoc n i k, ← Nat.add_assoc i k 1]
      exact edgeAt (i+k) (by omega)

theorem honest {n x : Nat} (hx : x < n) : Expansion n x (rumorSeq 2 n x) := by
  have bound : ∀ i, rumorSeq 2 n x i < n+i := by
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact upper _ (by omega)
  refine ⟨rfl, fun i => by have := bound i; omega, ?_⟩
  intro i
  rw [rumorSeq, show i+1+n=n+i+1 by omega]
  exact next_edge (bound i)

theorem unique_gives_counterexample {n x : Nat} (hx : x < n) (h : UniqueInfinite n x) :
    ∀ i, rumorSeq 2 n x i ≠ 0 := by
  obtain ⟨u,_,hu,he⟩ := h
  rw [he _ (honest hx)]
  exact hu

end BinaryRumor
#print axioms BinaryRumor.dichotomy
#print axioms BinaryRumor.unique_gives_counterexample
