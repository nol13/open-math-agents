import Std
/-!
# Unbounded delay in every base for the rumor sequence

Standalone Lean 4.33.1. The recurrence is from the Left to Solve statement
by @bear20252026. Fits has the same definition as in RumorRuns.lean.
This is a lower bound. Universal termination remains unresolved here.

For every fixed base b ≥ 2, factor C and threshold L, unbounded_gap
constructs a normalized positive seed at n ≥ L with a length-t free
weighted expansion and no greedy zero through step C*t.

Set g = b-1, R = b + ... + b^(s-1), m = R-s and n = m-1.
For sufficiently large s ≡ 1 mod b, take x = (m+1)/b. The free word
is 0 followed by s maximal digits. The greedy first step gives 1.
Theorem seed_one gives a quantitative bound from this point, even
without the congruence on s.

After s more steps the value is b at row R. Start the block argument
two steps later at M = R+2, with value b^3. Use scaled coordinates
u_i = g*z_i and v_i = g*(M+i)+b-u_i. Both obey Walk. For a block of
s steps beginning at p = g*M, the total subtracted from b^s*u_0
lies between (p+1)*A and (p+g*s)*A for an integer A. If b^s ≤ p
and p+g*s+b ≤ b^s+K, then 0 < u_0 and K*u_0 < b^s force A = u_0-1.
Hence 0 < v_s ≤ K*u_0. Alternate the two coordinates at each block.
For k blocks take K = g*(2+k*s). The cost condition is K^k*g*b^3 < b^s.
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

def Walk (b g p : Nat) (u : Nat → Nat) : Prop :=
  ∀ i, ∃ d : Nat, b*u i = u (i+1) + (p+g*(i+1))*d

theorem bundle {b g p : Nat} {u : Nat → Nat} (hg : 0 < g) (w : Walk b g p u) (s : Nat) :
    ∃ A : Nat, u s + (p+1)*A ≤ b^s*u 0 ∧ b^s*u 0 ≤ u s + (p+g*s)*A := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨A,lo,hi⟩ := ih
    obtain ⟨d,h⟩ := w s
    refine ⟨b*A+d,?_⟩
    have l := Nat.mul_le_mul_left b lo
    have t := Nat.mul_le_mul_left b hi
    rw [Nat.mul_add,Nat.mul_left_comm b (p+1) A] at l
    rw [Nat.mul_add,Nat.mul_left_comm b (p+g*s) A] at t
    have l' := Nat.mul_le_mul_right d (show p+1 ≤ p+g*(s+1) by rw [Nat.mul_succ]; omega)
    have t' := Nat.mul_le_mul_right (b*A) (show p+g*s ≤ p+g*(s+1) by rw [Nat.mul_succ]; omega)
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add (p+1),Nat.mul_add (p+g*s.succ)]
    simp only [Nat.succ_eq_add_one]
    omega

theorem one_block {b g p s K : Nat} {u v : Nat → Nat} (hb : 0 < b) (hg : 0 < g) (w : Walk b g p u)
    (pair : ∀ i, u i + v i = p+g*i+b)
    (lo : b^s ≤ p) (hi : p+g*s+b ≤ b^s+K) (hu : 0 < u 0)
    (bound : K*u 0 < b^s) :
    0 < v s ∧ v s ≤ K*u 0 := by
  obtain ⟨A,h1,h2⟩ := bundle hg w s
  have ha : A < u 0 := by
    by_cases h : A < u 0
    · exact h
    have hh := Nat.mul_le_mul_right (u 0) lo
    have hb2 := Nat.mul_le_mul_left (p+1) (show u 0 ≤ A by omega)
    rw [Nat.succ_mul] at hb2
    omega
  have h3 := Nat.mul_le_mul_right A (show p+g*s ≤ b^s + K by omega)
  rw [Nat.add_mul (b^s) K] at h3
  have h4 := Nat.mul_le_mul_left (b^s) (show A+1 ≤ u 0 by omega)
  have h5 := Nat.mul_le_mul_left K (show A+1 ≤ u 0 by omega)
  rw [Nat.mul_succ] at h4 h5
  have h6 := pair s
  have ha' : u 0 ≤ A+1 := by
    by_cases h : u 0 ≤ A+1
    · exact h
    have h7 := Nat.mul_le_mul_left (b^s) (show A+1+1 ≤ u 0 by omega)
    rw [Nat.mul_succ,Nat.mul_succ] at h7
    omega
  have h8 := Nat.mul_le_mul_right A lo
  have h9 := Nat.mul_le_mul_left (b^s) ha'
  rw [Nat.mul_succ] at h9
  rw [Nat.succ_mul] at h1
  omega

theorem walk_shift {b g p : Nat} {u : Nat → Nat} (w : Walk b g p u) (s : Nat) :
    Walk b g (p+g*s) (fun j => u (s+j)) := by
  intro j
  have h := w (s+j)
  rw [Nat.add_assoc s j 1,Nat.mul_add g,← Nat.add_assoc p] at h
  exact h

theorem blocks {b g s K : Nat} (k : Nat) {p : Nat} {u v : Nat → Nat}
    (hb : 0 < b) (hg : 0 < g)
    (wu : Walk b g p u) (wv : Walk b g p v) (pair : ∀ i, u i + v i = p+g*i+b)
    (lo : b^s ≤ p) (hi : p+g*(k*s)+b ≤ b^s+K) (hu : 0 < u 0)
    (bound : K^k*u 0 < b^s) : 0 < u (k*s) ∧ 0 < v (k*s) := by
  induction k generalizing p u v with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at bound
    rw [Nat.zero_mul]
    have := pair 0
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.mul_add] at hi
    rw [Nat.succ_mul]
    rw [Nat.pow_succ,Nat.mul_assoc] at bound
    have hk : 0 < K := by omega
    have h0 := Nat.le_mul_of_pos_left (K*u 0) (Nat.pow_pos (n:=k) hk)
    obtain ⟨hv,hv'⟩ := one_block (v:=v) (K:=K) (s:=s) hb hg wu pair lo (by omega) hu (by omega)
    have r := ih (walk_shift wv s) (walk_shift wu s) (by
      intro j
      have h := pair (s+j)
      rw [Nat.mul_add] at h
      omega) (by omega) (by omega)
      hv (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (K^k) hv') bound)
    rw [Nat.add_comm (k*s) s]
    exact r.symm

theorem total_step {b g : Nat} (e : b = g+1) (p i : Nat) :
    b*(p+g*i+b) = p+g*(i+1)+b + (p+g*(i+1))*g := by
  have h : p+g*i+b = p+g*(i+1)+1 := by rw [Nat.mul_succ]; omega
  rw [h,Nat.mul_succ, Nat.mul_comm b, e,Nat.mul_succ]
  omega

theorem pair_walk {b g m y : Nat} (e : b = g+1) (hg : 0 < g) (hy : y < m) :
    let u := fun i => g*rumorSeq b m y i
    let v := fun i => g*m+g*i+b-u i
    Walk b g (g*m) u ∧ Walk b g (g*m) v ∧ (∀ i, u i + v i = g*m+g*i+b) := by
  let z := rumorSeq b m y
  let u := fun i => g*z i
  let v := fun i => g*m+g*i+b-u i
  have ub (i) : z i < m+i := by
    cases i with
    | zero => exact hy
    | succ i =>
      unfold z
      rw [rumorSeq,Nat.add_comm (i+1)]
      exact Nat.mod_lt _ (by omega)
  have pair (i) : u i + v i = g*m+g*i+b := by
    have h := Nat.mul_le_mul_left g (Nat.le_of_lt (ub i))
    rw [Nat.mul_add] at h
    unfold v u
    omega
  have step (i) : ∃ d ≤ g, b*u i = u (i+1) + (g*m+g*(i+1))*d := by
    let r := m+(i+1)
    have hr : 0 < r := by unfold r; omega
    let d := b*z i / r
    have hd : d < b := by
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      have := ub i
      exact Nat.mul_lt_mul_of_pos_left (show z i < r by unfold r; omega) (by omega)
    have h : b*z i = z (i+1) + r*d := by
      unfold z
      rw [rumorSeq,Nat.add_comm (i+1)]
      exact (Nat.mod_add_div (b*z i) r).symm
    refine ⟨d,by omega,?_⟩
    unfold u
    rw [Nat.mul_left_comm b g, h, Nat.mul_add, ← Nat.mul_assoc g r d, ← Nat.mul_add]
  refine ⟨fun i => ?_,fun i => ?_,pair⟩
  · obtain ⟨d,_,h⟩ := step i
    exact ⟨d,h⟩
  · obtain ⟨d,hd,h⟩ := step i
    refine ⟨g-d,?_⟩
    change b*v i = v (i+1) + (g*m+g*(i+1))*(g-d)
    have t := total_step e (g*m) i
    rw [← pair i, Nat.mul_add b, ← pair (i+1)] at t
    have l := Nat.mul_le_mul_left (g*m+g*(i+1)) hd
    rw [Nat.mul_sub (g*m+g*(i+1))]
    omega

theorem max_digits {b g : Nat} (e : b = g+1) (hg : 0 < g) (s m q z : Nat)
    (hz : g*z + q = g*m+b) (hend : b^s*q = g*(m+s)+b) :
    Fits b m z (List.replicate s g) := by
  induction s generalizing m q z with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at hend
    change z = 0
    have := Nat.le_mul_of_pos_left z hg
    omega
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_assoc, show m+s.succ=m+1+s by omega] at hend
    have h : b*q ≤ g*(m+1)+b := by
      apply Nat.le_of_mul_le_mul_left (c:=b^s) _ (Nat.pow_pos (by omega))
      have lb := Nat.le_trans (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left (show 2 ≤ b by omega) s)
      have h1 := Nat.mul_le_mul_right (g*(m+1)+b) lb
      rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_left s (show g ≤ g*(m+1)+b by omega)
      rw [Nat.mul_comm s g] at h2
      rw [Nat.mul_add g (m+1) s] at hend
      omega
    have r := total_step e 0 m
    rw [Nat.zero_add,Nat.zero_add, ← hz,Nat.mul_add b, Nat.mul_left_comm b g,
      Nat.mul_assoc g (m+1)] at r
    have l : (m+1)*g ≤ b*z := by
      apply Nat.le_of_mul_le_mul_left _ hg
      omega
    rw [List.replicate_succ]
    refine ⟨by omega,b*z-(m+1)*g,by omega,ih (m+1) (b*q) _ ?_ hend⟩
    rw [Nat.mul_sub]
    omega

theorem free {b g s n x : Nat} (e : b = g+1) (hg : 0 < g)
    (he : g*(n+1+s)+b=b^s) (hx : b*x=n+2) :
    Fits b n x (0 :: List.replicate s g) := by
  refine ⟨by omega,n+2,by omega,max_digits e hg s (n+1) 1 _ ?_ (by omega)⟩
  rw [Nat.mul_succ g (n+1)]
  omega

theorem shift (b n x a k : Nat) :
    rumorSeq b n x (a+k) = rumorSeq b (n+a) (rumorSeq b n x a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq]
    congr 1
    omega

theorem grow (b n x j : Nat) (h : ∀ i, 1 ≤ i → i ≤ j → b^i*x < n+i) :
    rumorSeq b n x j = b^j*x := by
  induction j with
  | zero => simp [rumorSeq]
  | succ j ih =>
    have r := h (j+1) (by omega) (by omega)
    rw [rumorSeq,ih (fun i a c => h i a (by omega)), ← Nat.mul_assoc, ← Nat.pow_succ']
    rw [Nat.add_comm (j+1), Nat.mod_eq_of_lt r]

theorem seed_start {b g s m : Nat} (hb : 1 < b)
    (e : g*(m+s)+b=b^s) (hs : 1 ≤ s) (hm : b^(s-1) < m) (hr : b^3 < m+s) :
    rumorSeq b m 1 (s+2) = b^3 := by
  have hb3 : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have h1 : rumorSeq b m 1 (s-1) = b^(s-1)*1 := by
    apply grow
    intro i _ hi
    have := Nat.pow_le_pow_right (show 0 < b by omega) hi
    omega
  have h2 : rumorSeq b m 1 s = b := by
    have h : b*rumorSeq b m 1 (s-1) = b^s := by
      rw [h1,Nat.mul_one, ← Nat.pow_succ',show (s-1).succ=s by omega]
    have hstep : rumorSeq b m 1 s = (b*rumorSeq b m 1 (s-1)) % (m+s) := by
      conv => lhs; rw [show s=s-1+1 by omega, rumorSeq]
      rw [show s-1+1+m=m+s by omega]
    rw [hstep,h,← e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have h3 : rumorSeq b (m+s) b 2 = b^2*b := by
    apply grow
    intro i _ hi
    rw [← Nat.pow_succ]
    have := Nat.pow_le_pow_right (show 0 < b by omega) (show i+1 ≤ 3 by omega)
    rw [Nat.succ_eq_add_one]; omega
  rw [shift,h2,h3,← Nat.pow_succ]

theorem seed_one {b g s m k : Nat} (e : b = g+1) (hg : 0 < g)
    (he : g*(m+s)+b=b^s) (hs : 1 ≤ s) (hm : b^(s-1) < m) (hr : b^3 < m+s)
    (bound : (g*(2+k*s))^k*(g*b^3) < b^s) :
    ∀ j ≤ s+2+k*s, rumorSeq b m 1 j ≠ 0 := by
  have h0 := seed_start (by omega) he hs hm hr
  have hh := pair_walk e hg (show b^3 < m+(s+2) by omega)
  have lo : b^s ≤ g*(m+(s+2)) := by
    rw [← Nat.add_assoc,Nat.mul_add g (m+s),Nat.mul_two]
    omega
  have hi : g*(m+(s+2))+g*(k*s)+b ≤ b^s+g*(2+k*s) := by
    rw [← Nat.add_assoc m, Nat.mul_add g (m+s), Nat.mul_add g 2]
    omega
  have pos := Nat.mul_pos hg (Nat.pow_pos (n:=3) (show 0 < b by omega))
  have endpos : 0 < rumorSeq b m 1 (s+2+k*s) := by
    rw [shift,h0]
    have h := (blocks k (by omega) hg hh.1 hh.2.1 hh.2.2 lo hi pos bound).1
    exact Nat.pos_of_mul_pos_left h
  intro i hi hz
  have stay (j : Nat) (hj : i ≤ j) : rumorSeq b m 1 j = 0 := by
    induction hj with
    | refl => exact hz
    | step _ ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]
  exact Nat.ne_of_gt endpos (stay _ hi)

theorem delay {b g s n x k : Nat} (e : b = g+1) (hg : 0 < g)
    (he : g*(n+1+s)+b=b^s) (hx : b*x=n+2)
    (hs : 1 ≤ s) (hm : b^(s-1) < n+1) (hr : b^3 < n+1+s)
    (bound : (g*(2+k*s))^k*(g*b^3) < b^s) :
    Fits b n x (0 :: List.replicate s g) ∧
    ∀ j ≤ s+3+k*s, rumorSeq b n x j ≠ 0 := by
  have a := Nat.pow_pos (n:=s-1) (show 0 < b by omega)
  have first : rumorSeq b n x 1 = 1 := by
    change b*x%(1+n) = 1
    rw [Nat.mod_eq_sub_mod (by omega : 1+n ≤ b*x), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨free e hg he hx,?_⟩
  intro j hj
  cases j with
  | zero =>
    change x ≠ 0
    intro hz
    rw [hz,Nat.mul_zero] at hx
    omega
  | succ j =>
    rw [Nat.add_comm j 1,shift,first]
    exact seed_one e hg he hs hm hr bound j (by omega)
theorem square (q : Nat) (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction hq with
  | refl => decide
  | @step q hq ih =>
    have h := Nat.mul_le_mul_right q hq
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    change 4 ≤ q at hq
    omega

theorem rows {b g : Nat} (e : b = g+1) (hg : 0 < g) (s : Nat) (hs : 3 ≤ s) :
    ∃ R, g*R+b=b^s ∧ b ∣ R ∧ b^(s-1)+b^(s-2) ≤ R := by
  induction hs with
  | refl =>
    refine ⟨b*b+b,?_,⟨b+1,by rw [Nat.mul_succ]⟩,?_⟩
    · have a : g*b+b=b*b := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,← e]
      rw [Nat.mul_add,← Nat.mul_assoc, Nat.add_assoc,a,← Nat.add_mul, a,
        Nat.pow_succ,Nat.pow_two]
    · change b^2+b^1 ≤ _
      rw [Nat.pow_two,Nat.pow_one]
      exact Nat.le_refl _
  | @step s hs ih =>
    obtain ⟨R,h,_,l⟩ := ih
    refine ⟨b*R+b,?_,⟨R+1,by rw [Nat.mul_succ]⟩,?_⟩
    · rw [Nat.pow_succ', ← h, Nat.mul_add g, Nat.mul_left_comm g b,
        Nat.add_assoc, ← Nat.succ_mul g b, Nat.succ_eq_add_one, ← e, Nat.mul_add b]

    · have hh := Nat.mul_le_mul_left b l
      change 3 ≤ s at hs
      rw [Nat.mul_add, ← Nat.pow_succ', ← Nat.pow_succ', show (s-1).succ=s.succ-1 by omega,
        show (s-2).succ=s.succ-2 by omega] at hh
      omega

theorem exponent {b g k q : Nat} (e : b = g+1) (hg : 0 < g) (h : 3*k+4 ≤ q) :
    (g*(2+k*(b^q+1)))^k*(g*b^3) < b^(b^q+1) := by
  have hb : 2 ≤ b := by omega
  have hp : 0 < b := by omega
  have a : k+1 ≤ b^(q-1) := Nat.le_trans (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left hb k) (Nat.pow_le_pow_right hp (by omega)))
  have h1 : b^q+1 ≤ b^(q+1) := by
    have := Nat.pow_pos (n:=q) hp
    have := Nat.mul_le_mul_left (b^q) hb
    rw [Nat.pow_succ]
    omega
  have h2 : g*(2+k*(b^q+1)) ≤ b^(2*q+1) := by
    have l : 2+k*(b^q+1) ≤ (k+1)*(b^q+1) := by
      rw [Nat.succ_mul]
      have := Nat.pow_pos (n:=q) hp
      omega
    have t := Nat.mul_le_mul (show g ≤ b by omega) (Nat.le_trans l (Nat.mul_le_mul a h1))
    rw [← Nat.pow_add,← Nat.pow_succ',show (q-1+(q+1)).succ=2*q+1 by omega] at t
    exact t
  have h3 : g*b^3 ≤ b^4 := by
    rw [show b^4 = b*b^3 from Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left h2 k) h3) ?_
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  have h4 := Nat.mul_le_mul_right k (show 2*q+1 ≤ q*3 by omega)
  rw [Nat.mul_assoc] at h4
  have h5 := Nat.mul_le_mul_left q (show 3*k+1 ≤ q by omega)
  rw [Nat.mul_succ] at h5
  have := Nat.le_trans (square q (by omega)) (Nat.pow_le_pow_left hb q)
  omega

theorem unbounded_gap (b C L : Nat) (hb : 1 < b) :
    ∃ n ≥ L, ∃ x, 0 < x ∧ x < n ∧ ∃ ds : List Nat, Fits b n x ds ∧
      ∀ j ≤ C*ds.length, rumorSeq b n x j ≠ 0 := by
  let g := b-1
  let k := C+L
  let q := 3*k+4
  let s := b^q+1
  have e : b = g+1 := by unfold g; omega
  have hg : 0 < g := by omega
  have hq : 3*k+4 ≤ q := Nat.le_refl _
  have hp : 0 < b := by omega
  have hs : 3*k+6 ≤ s := by
    have := Nat.le_trans (show q+1 ≤ 2^q from Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb q)
    unfold s
    omega
  obtain ⟨R,he,dv,lb⟩ := rows e hg s (by omega)
  have h1 : s < b^(s-2) := by
    have := Nat.le_trans (square (s-2) (by omega)) (Nat.pow_le_pow_left hb (s-2))
    have := Nat.mul_le_mul_right (s-2) (show 4 ≤ s-2 by omega)
    omega
  have h2 := Nat.pow_le_pow_right hp (show s-2 ≤ s-1 by omega)
  have h3 := Nat.pow_le_pow_right hp (show 3 ≤ s-1 by omega)
  let n := R-s-1
  let x := (n+2)/b
  have hn : n+1+s = R := by unfold n; omega
  have hx : b*x=n+2 := by
    have dv' : b ∣ s-1 := by
      refine ⟨b^(q-1),?_⟩
      unfold s
      rw [Nat.add_sub_cancel,← Nat.pow_succ',show (q-1).succ=q by omega]
    apply Nat.mul_div_cancel'
    rw [show n+2=R-(s-1) by omega]
    exact Nat.dvd_sub dv dv'
  have xpos : 0 < x := by
    by_cases h : x=0
    · rw [h,Nat.mul_zero] at hx; omega
    exact Nat.pos_of_ne_zero h
  have xn : x < n := by
    have := Nat.mul_le_mul_right x (show 2 ≤ b by omega)
    omega
  rw [← hn] at he
  obtain ⟨f,r⟩ := delay e hg he hx (by omega) (by omega) (by omega) (exponent e hg hq)
  refine ⟨n,by unfold k at hs; omega,x,xpos,xn,0::List.replicate s g,f,?_⟩
  intro j hj
  apply r
  rw [List.length_cons,List.length_replicate,Nat.mul_succ] at hj
  have := Nat.mul_le_mul_right s (show C ≤ k by unfold k; omega)
  have h : C ≤ k := by unfold k; omega
  omega

end RumorRuns
#print axioms RumorRuns.seed_one
#print axioms RumorRuns.unbounded_gap
