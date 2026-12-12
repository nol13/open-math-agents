import Std
/-!
# Short free expansions can have arbitrarily long greedy delays

This file proves two unconditional results about OEIS A177356.
It does not prove or refute universal termination. Run it independently
with Lean 4.33.1. The recurrence is from the Left to Solve statement by
@bear20252026. Fits has the same meaning as in RumorRuns.lean.

Theorem unbounded_gap. For any proposed factor C and threshold L there
is an offset n ≥ L and a normalized positive seed with a finite binary
weighted expansion of length t but no actual zero through step C*t.

Construction. Use odd s, N = 2^s, n = N-s-3, x = (n+2)/2. One expansion
is a zero followed by s ones. It takes the larger residual n+2 in place
of the greedy 1 at the first step. The true trajectory equals N after
2s steps. At row m = n+2s its reflection m+2-N is only s-1.

For either coordinate u in a pair with u_i + v_i = m+i+2, the bundled
s-step transition has u_s + (m+1)A ≤ N u_0 ≤ u_s + (m+s)A for a natural
number A. Provided N ≤ m, m+s+2 ≤ N+K and 0 < K u_0 < N, the interval
forces A = u_0-1 and 0 < v_s ≤ K u_0. Alternate the coordinates for k
blocks. Taking K = (k+1)s works while K^k (s-1) < N.

Theorem seed_one. Since the true first step gives 1, the same construction
yields an explicit lower bound for the original seed-one sequence.
-/
namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356
open OMA.S_oeis_a177356
namespace RumorRuns
def Fits (b : Nat) : Nat → Nat → List Nat → Prop
  | _, x, [] => x = 0
  | n, x, d :: ds =>
    d < b ∧ ∃ y, b*x = y + (n+1)*d ∧ Fits b (n+1) y ds

def Walk (m : Nat) (u : Nat → Nat) : Prop :=
  ∀ j, 2*u j = u (j+1) ∨ 2*u j = m+j+1+u (j+1)

theorem bundle {m : Nat} {u : Nat → Nat} (w : Walk m u) (s : Nat) :
    ∃ A : Nat, u s + (m+1)*A ≤ 2^s*u 0 ∧ 2^s*u 0 ≤ u s + (m+s)*A := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨A,lo,hi⟩ := ih
    have t : (m+s.succ)*A = (m+s)*A + A := by
      rw [Nat.add_succ,Nat.succ_mul]
    rw [Nat.pow_succ',Nat.mul_assoc]
    cases w s with
    | inl h =>
      refine ⟨2*A,?_⟩
      rw [Nat.mul_left_comm (m+1) 2, Nat.mul_left_comm (m+s.succ) 2]
      omega
    | inr h =>
      refine ⟨2*A+1,?_⟩
      rw [Nat.mul_succ,Nat.mul_succ (m+s.succ),Nat.mul_left_comm (m+1) 2,
        Nat.mul_left_comm (m+s.succ) 2]
      omega

theorem one_block {m s K : Nat} {u v : Nat → Nat} (w : Walk m u)
    (pair : ∀ i, u i + v i = m+i+2)
    (lo : 2^s ≤ m) (hi : m+s+2 ≤ 2^s+K) (hu : 0 < u 0)
    (bound : K*u 0 < 2^s) :
    0 < v s ∧ v s ≤ K*u 0 := by
  obtain ⟨A,h1,h2⟩ := bundle w s
  have ha : A < u 0 := by
    by_cases h : A < u 0
    · exact h
    have hh := Nat.mul_le_mul_right (u 0) lo
    have hb := Nat.mul_le_mul_left (m+1) (show u 0 ≤ A by omega)
    rw [Nat.succ_mul] at hb
    omega
  have h3 := Nat.mul_le_mul_right A (show m+s ≤ 2^s + K by omega)
  rw [Nat.add_mul (2^s) K] at h3
  have h4 := Nat.mul_le_mul_left (2^s) (show A+1 ≤ u 0 by omega)
  have h5 := Nat.mul_le_mul_left K (show A+1 ≤ u 0 by omega)
  rw [Nat.mul_succ] at h4 h5
  have h6 := pair s
  have ha' : u 0 ≤ A+1 := by
    by_cases h : u 0 ≤ A+1
    · exact h
    have h7 := Nat.mul_le_mul_left (2^s) (show A+1+1 ≤ u 0 by omega)
    rw [Nat.mul_succ,Nat.mul_succ] at h7
    omega
  have h8 := Nat.mul_le_mul_right A lo
  have h9 := Nat.mul_le_mul_left (2^s) ha'
  rw [Nat.mul_succ] at h9
  rw [Nat.succ_mul] at h1
  omega

theorem blocks {s K : Nat} (k : Nat) {m : Nat} {u v : Nat → Nat}
    (wu : Walk m u) (wv : Walk m v) (pair : ∀ i, u i + v i = m+i+2)
    (lo : 2^s ≤ m) (hi : m+k*s+2 ≤ 2^s+K) (hu : 0 < u 0)
    (bound : K^k*u 0 < 2^s) : 0 < u (k*s) ∧ 0 < v (k*s) := by
  induction k generalizing m u v with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at bound
    rw [Nat.zero_mul]
    have := pair 0
    omega
  | succ k ih =>
    rw [Nat.succ_mul] at hi ⊢
    rw [Nat.pow_succ,Nat.mul_assoc] at bound
    have hk : 0 < K := by omega
    have h0 := Nat.le_mul_of_pos_left (K*u 0) (Nat.pow_pos (n:=k) hk)
    obtain ⟨hv,hv'⟩ := one_block (v:=v) (K:=K) (s:=s) wu pair lo (by omega) hu (by omega)
    have a : Walk (m+s) (fun j => v (s+j)) := by
      intro j
      rw [Nat.add_assoc m s j]
      exact wv (s+j)
    have c : Walk (m+s) (fun j => u (s+j)) := by
      intro j
      rw [Nat.add_assoc m s j]
      exact wu (s+j)
    have r := ih a c (by intro j; have := pair (s+j); omega) (by omega) (by omega)
      hv (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (K^k) hv') bound)
    rw [Nat.add_comm (k*s) s]
    exact r.symm

theorem ones (s m q : Nat) (e : 2^s*q = m+s+2) :
    Fits 2 m (m+2-q) (List.replicate s 1) := by
  induction s generalizing m q with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at e
    simp [Fits,show m+2-q = 0 by omega]
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at e
    have h : 2*q ≤ m+3 := by
      apply Nat.le_of_mul_le_mul_left (c:=2^s) _ (Nat.two_pow_pos _)
      have h1 := Nat.mul_le_mul_right (m+3) (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
      rw [Nat.succ_mul] at h1
      have h2 := Nat.le_mul_of_pos_right s (show m+3 > 0 by omega)
      omega
    rw [List.replicate_succ]
    exact ⟨by decide,m+1+2-2*q,by omega,ih (m+1) (2*q) (by omega)⟩

theorem free {s n x : Nat} (e : n+s+3 = 2^s) (hx : 2*x = n+2) :
    Fits 2 n x (0 :: List.replicate s 1) := by
  exact ⟨by decide,n+1+2-1, by omega, ones s (n+1) 1 (by omega)⟩

theorem shift (n x a k : Nat) :
    rumorSeq 2 n x (a+k) = rumorSeq 2 (n+a) (rumorSeq 2 n x a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq]
    congr 1
    omega

theorem grow (n x j : Nat) (h : ∀ i, 1 ≤ i → i ≤ j → 2^i*x < n+i) :
    rumorSeq 2 n x j = 2^j*x := by
  induction j with
  | zero => simp [rumorSeq]
  | succ j ih =>
    have r := h (j+1) (by omega) (by omega)
    rw [rumorSeq,ih (fun i a c => h i a (by omega)), ← Nat.mul_assoc, ← Nat.pow_succ']
    rw [Nat.add_comm (j+1), Nat.mod_eq_of_lt r]

theorem begin_blocks {s n x : Nat} (e : n+s+3 = 2^s) (hx : 2*x = n+2)
    (hs : 5 ≤ s) (hn : s+3 < n) :
    rumorSeq 2 n x (2*s) = 2^s := by
  have p : 2^(s-1)*2 = 2^s := by rw [← Nat.pow_succ, show (s-1).succ=s by omega]
  have first : rumorSeq 2 n x 1 = 1 := by
    change 2*x % (1+n) = 1
    rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*x),Nat.mod_eq_of_lt (by omega)]
    omega
  have last : rumorSeq 2 n x s = 2^(s-1) := by
    have hg : rumorSeq 2 (n+1) 1 (s-1) = 2^(s-1)*1 := by
      apply grow
      intro i _ hi
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) hi
      omega
    have h := shift n x 1 (s-1)
    rw [first,hg,show 1+(s-1)=s by omega,Nat.mul_one] at h
    exact h
  have second : rumorSeq 2 n x (s+1) = 2 := by
    rw [rumorSeq,last,Nat.mod_eq_sub_mod (by omega : s+1+n ≤ 2*2^(s-1)),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have gt : rumorSeq 2 (n+(s+1)) 2 (s-1) = 2^(s-1)*2 := by
    apply grow
    intro i _ hi
    by_cases hi' : i = s-1
    · rw [hi']; omega
    have h := Nat.pow_le_pow_right (show 0 < 2 by omega) (show i+1 ≤ s-1 by omega)
    rw [Nat.pow_succ] at h
    omega
  rw [show 2*s=s+1+(s-1) by omega,shift,second,gt,p]

theorem pair_walk {m y : Nat} (hy : y < m) :
    let u := rumorSeq 2 m y
    let v := fun i => m+i+2-u i
    Walk m u ∧ Walk m v ∧ (∀ i, u i + v i = m+i+2) := by
  let u := rumorSeq 2 m y
  have ub (i) : u i < m+i := by
    cases i with
    | zero => exact hy
    | succ i =>
      unfold u
      rw [rumorSeq,Nat.add_comm (i+1)]
      exact Nat.mod_lt _ (by omega)
  have a : Walk m u := by
    intro j
    have : u (j+1) = 2*u j%(m+j+1) := by
      unfold u
      rw [rumorSeq,show j+1+m=m+j+1 by omega]
    rw [this]
    by_cases ht : 2*u j < m+j+1
    · left; exact (Nat.mod_eq_of_lt ht).symm
    · right
      have := ub j
      rw [Nat.mod_eq_sub_mod (by omega : m+j+1 ≤ 2*u j),Nat.mod_eq_of_lt (by omega)]
      omega
  let v := fun i => m+i+2-u i
  have b (i) : u i + v i = m+i+2 := by unfold v; have := ub i; omega
  refine ⟨a,?_,b⟩
  intro j
  change 2*v j = v (j+1) ∨ 2*v j = m+j+1+v (j+1)
  have := a j
  have := b j
  have := b (j+1)
  omega

theorem survives {s n x k : Nat} (e : n+s+3 = 2^s) (hx : 2*x = n+2)
    (hs : 5 ≤ s) (hn : s+3 < n) (bound : ((k+1)*s)^k*(s-1) < 2^s) :
    ∀ i ≤ 2*s+k*s, rumorSeq 2 n x i ≠ 0 := by
  have h := begin_blocks e hx hs hn
  have hh := pair_walk (show 2^s < n+2*s by omega)
  have hv : n+2*s+0+2-rumorSeq 2 (n+2*s) (2^s) 0 = s-1 := by rw [rumorSeq]; omega
  have endpos : 0 < rumorSeq 2 n x (2*s+k*s) := by
    rw [shift,h]
    exact (blocks (K:=(k+1)*s) (s:=s) k hh.2.1 hh.1 (fun i => (Nat.add_comm ..).trans (hh.2.2 i))
      (by omega) (by rw [Nat.succ_mul k s]; omega)
      (by simpa only [hv] using (show 0 < s-1 by omega)) (by rw [hv]; exact bound)).2
  intro i hi hz
  have stay (j : Nat) (hj : i ≤ j) : rumorSeq 2 n x j = 0 := by
    induction hj with
    | refl => exact hz
    | step _ ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]
  exact Nat.ne_of_gt endpos (stay _ hi)

theorem square (q : Nat) (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction hq with
  | refl => decide
  | @step q hq ih =>
    have h := Nat.mul_le_mul_right q hq
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    change 4 ≤ q at hq
    omega

theorem exponent {k q : Nat} (h : 2*k+4 ≤ q) :
    ((k+1)*(2^q+1))^k*(2^q+1-1) < 2^(2^q+1) := by
  have a : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have c := Nat.two_pow_pos q
  have d : 2^q+1 ≤ 2^(q+1) := by rw [Nat.pow_succ]; omega
  have w := Nat.pow_le_pow_left (Nat.mul_le_mul a d) k
  rw [← Nat.pow_add, ← Nat.pow_mul] at w
  rw [Nat.add_sub_cancel]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^q) w) ?_
  rw [← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have l := Nat.mul_le_mul_right k (show k+(q+1) ≤ q*2 by omega)
  rw [Nat.mul_assoc] at l
  have p := Nat.mul_le_mul_left q (show 2*k+1 ≤ q by omega)
  rw [Nat.mul_succ] at p
  have := square q (by omega)
  omega

theorem unbounded_gap (C L : Nat) :
    ∃ n ≥ L, ∃ x, 0 < x ∧ x < n ∧ ∃ ds : List Nat, Fits 2 n x ds ∧
      ∀ j ≤ C*ds.length, rumorSeq 2 n x j ≠ 0 := by
  let k := C+L
  let q := 2*k+4
  let s := 2^q+1
  let n := 2^s-s-3
  let x := (n+2)/2
  have hq : 2*k+4 ≤ q := Nat.le_refl _
  have hs : 2*k+6 ≤ s := by
    have := Nat.lt_two_pow_self (n:=q)
    unfold s
    omega
  have big := square s (by omega)
  have big' := Nat.mul_le_mul_right s (show 4 ≤ s by omega)
  have hn : s+3 < n := by unfold n; omega
  have e : n+s+3 = 2^s := by unfold n; omega
  have even (t : Nat) (h : 1 ≤ t) : 2^t%2 = 0 := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.pow_succ',Nat.mul_mod_right]
  have a := even q (by omega)
  have b := even s (by omega)
  have hx : 2*x = n+2 := by unfold x; unfold s at e; omega
  refine ⟨n,by omega,x,by omega,by omega,0 :: List.replicate s 1,free e hx,?_⟩
  intro j hj
  apply survives e hx (by omega) hn (exponent hq) j
  rw [List.length_cons,List.length_replicate,Nat.mul_succ] at hj
  have := Nat.mul_le_mul_right s (show C ≤ k by omega)
  omega


/-- Quantitative version for the literal seed-one problem.
Choosing q = ceil(log_2 s) and k = floor((s/q-1)/2) gives a lower
bound of order s^2/log s along this explicit sequence of offsets. -/
theorem seed_one {s q k : Nat} (hs : 5 ≤ s) (ho : s % 2 = 1)
    (hq : s ≤ 2^q) (hk : k+1 ≤ s) (he : (2*k+1)*q ≤ s) :
    ∀ j < (k+2)*s, rumorSeq 2 (2^s-s-2) 1 j ≠ 0 := by
  let n := 2^s-s-3
  let x := (n+2)/2
  have big := square s (by omega)
  have big' := Nat.mul_le_mul_right s (show 4 ≤ s by omega)
  have hn : s+3 < n := by unfold n; omega
  have e : n+s+3 = 2^s := by unfold n; omega
  have even : 2^s%2 = 0 := by
    cases s with
    | zero => omega
    | succ t => rw [Nat.pow_succ',Nat.mul_mod_right]
  have hx : 2*x = n+2 := by unfold x; omega
  have bound : ((k+1)*s)^k*(s-1) < 2^s := by
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_trans hk hq) hq) k
    rw [← Nat.pow_add, ← Nat.pow_mul] at h
    have h1 := Nat.mul_lt_mul_of_pos_left (show s-1 < 2^q by omega)
      (show 0 < ((k+1)*s)^k from Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
    refine Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right (2^q) h) ?_)
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.succ_mul, Nat.mul_comm (2*k) q, ← Nat.mul_assoc, Nat.mul_two] at he
    exact he
  have first : rumorSeq 2 n x 1 = 1 := by
    change 2*x % (1+n) = 1
    rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ 2*x),Nat.mod_eq_of_lt (by omega)]
    omega
  intro j hj
  have h := survives e hx hs hn bound (1+j) (by rw [Nat.add_mul k 2 s] at hj; omega)
  rw [shift,first,show n+1=2^s-s-2 by omega] at h
  exact h

end RumorRuns
#print axioms RumorRuns.unbounded_gap
#print axioms RumorRuns.seed_one
