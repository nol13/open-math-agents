import Std
/-!
# Terminating offsets in every progression and copies of live prefixes

Standalone Lean 4.33.1. The recurrence is from the Left to Solve statement
by @bear20252026. All results concern the original recurrence, with no
assumption of universal termination.

For fixed b ≥ 2 and x > 0, the start n(k) = x*b^k-k hits zero for the
first time at step k, for every k ≥ 4. The theorem balanced shows that,
with P = lcm(1,...,m), these explicit starts hit every residue modulo P
exactly once as k runs through any P consecutive integers ≥ max(m,4).
In particular every residue modulo m occurs P/m times for positive m.
The distribution concerns this family indexed by k, not the density of
terminating offsets among all offsets.

The key fact is that the powers of b have eventual period p < d modulo
each d > 1. If two starts agree modulo P, induction on d ≤ m shows their
exponents agree mod d. They agree mod p by induction, so the powers
already agree mod d. Subtracting the start equation gives the result.

Theorem terminating_copy shows that for any positive modulus one can
match both input residues, any finite prefix of quotient digits and the
exact positive endpoint of that prefix, with a start whose trajectory
then terminates. The starting offset and remaining time may be taken
arbitrarily large. This changes the input, so it does not settle whether
the original trajectory terminates.
-/

namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356
open OMA.S_oeis_a177356
namespace RumorDense

theorem repeat_pow (b m : Nat) (hm : 1 < m) :
    ∃ a p : Nat, a < m ∧ 0 < p ∧ p < m ∧ b^(a+p)%m = b^a%m := by
  by_cases h : ∃ i < m, b^i%m = 0
  · obtain ⟨i,hlt,hi⟩ := h
    refine ⟨i,1,hlt,by omega,hm,?_⟩
    rw [Nat.pow_succ,Nat.mul_mod,hi,Nat.zero_mul,Nat.zero_mod]
  let f := fun i : Nat => b^i%m-1
  have l (i : Nat) (hi : i < m) : f i < m-1 := by
    have nz : b^i%m ≠ 0 := fun he => h ⟨i,hi,he⟩
    have := Nat.mod_lt (b^i) (show 0 < m by omega)
    unfold f
    omega
  by_cases q : ∃ i j, i < j ∧ j < m ∧ f i = f j
  · obtain ⟨i,j,hij,hj,eq⟩ := q
    refine ⟨i,j-i,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (Nat.le_of_lt hij)]
    have hi' : b^i%m ≠ 0 := fun he => h ⟨i,by omega,he⟩
    have hj' : b^j%m ≠ 0 := fun he => h ⟨j,hj,he⟩
    unfold f at eq
    omega
  have nd : ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne e
    rw [List.mem_range] at hi hj
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact q ⟨i,j,lt,hj,e⟩
    · exact q ⟨j,i,gt,hi,e.symm⟩
  have sub : (List.range m).map f ⊆ List.range (m-1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (l j (List.mem_range.mp hj))
  have le := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at le
  omega

theorem period {b m a p : Nat} (hp : b^(a+p)%m = b^a%m) (k q : Nat) (hk : a ≤ k) :
    b^(k+p*q)%m = b^k%m := by
  induction q with
  | zero => simp
  | succ q ih =>
    let t := k+p*q-a
    have h : k+p*q=a+t := by unfold t; omega
    rw [← ih, Nat.mul_succ,show k+(p*q+p)=a+p+t by omega, h, Nat.pow_add b (a+p),
        Nat.pow_add b a t,Nat.mul_mod,Nat.mul_mod (b^a), hp]

theorem restore {u v m : Nat} (le : u ≤ v) (eq : v%m = u%m) :
    ∃ q, v=u+m*q := by
  have hu := Nat.mod_add_div u m
  have hv := Nat.mod_add_div v m
  refine ⟨v/m-u/m,?_⟩
  rw [Nat.mul_sub]
  omega
theorem square (q : Nat) (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction hq with
  | refl => decide
  | @step q hq ih =>
    have h := Nat.mul_le_mul_right q hq
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    change 4 ≤ q at hq
    omega

theorem size {b y k : Nat} (hb : 1 < b) (hy : 0 < y) (hk : 4 ≤ k) :
    4*k ≤ b^k*y := by
  have h := Nat.le_trans (square k hk) (Nat.pow_le_pow_left hb k)
  exact Nat.le_trans (Nat.mul_le_mul_right k hk)
    (Nat.le_trans h (Nat.le_mul_of_pos_right _ hy))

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

def First (b n x k : Nat) : Prop :=
  rumorSeq b n x k = 0 ∧ ∀ i < k, rumorSeq b n x i ≠ 0

theorem direct {b n x k : Nat} (hb : 1 < b) (hx : 0 < x)
    (hk : 4 ≤ k) (e : b^k*x=n+k) : First b n x k := by
  have s := size hb hx hk
  have lt (i : Nat) (hi : i < k) : b^i*x < n+i := by
    have a := Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (show 0 < b by omega) (show i+1 ≤ k from hi))
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    have := Nat.mul_le_mul_right (b^i*x) (show 2 ≤ b by omega)
    omega
  have good (i : Nat) (hi : i < k) : rumorSeq b n x i = b^i*x :=
    grow b n x i (fun j _ hj => lt j (by omega))
  constructor
  · cases k with
    | zero => omega
    | succ k =>
      rw [rumorSeq,good k (by omega), ← Nat.mul_assoc, ← Nat.pow_succ',e]
      rw [Nat.add_comm (k+1),Nat.mod_self]
  · intro i hi
    rw [good i hi]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) hx)

/-- Least common multiple of the integers from 1 through m. -/
def periodMod : Nat → Nat
  | 0 => 1
  | m+1 => Nat.lcm (periodMod m) (m+1)

theorem periodMod_pos (m : Nat) : 0 < periodMod m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (by omega : 0 < m+1)

theorem covers {j m : Nat} (hj : 0 < j) (h : j ≤ m) : j ∣ periodMod m := by
  induction h with
  | refl =>
    cases j with
    | zero => omega
    | succ j => exact Nat.dvd_lcm_right _ _
  | step _ ih => exact Nat.dvd_trans ih (Nat.dvd_lcm_left _ _)

theorem enough (m d : Nat) (hd : ∀ j, 0 < j → j ≤ m → j ∣ d) : periodMod m ∣ d := by
  induction m with
  | zero => exact Nat.one_dvd _
  | succ m ih =>
    exact Nat.lcm_dvd (ih (fun j h l => hd j h (by omega))) (hd _ (by omega) (by omega))

def start (b x k : Nat) := b^k*x-k

theorem recover {b x m i j : Nat} (hb : 1 < b) (hx : 0 < x)
    (hi : m ≤ i) (hij : i ≤ j)
    (he : start b x i % periodMod m = start b x j % periodMod m) :
    periodMod m ∣ j-i := by
  have sum (k : Nat) : start b x k + k = b^k*x := by
    unfold start
    have a := Nat.le_trans (show k+1 ≤ 2^k from Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb k)
    have s := Nat.le_mul_of_pos_right (b^k) hx
    omega
  apply enough
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hdm
    by_cases o : d = 1
    · rw [o]; exact Nat.one_dvd _
    obtain ⟨a,p,ha,hp,lt,r⟩ := repeat_pow b d (by omega)
    obtain ⟨q,hq⟩ := ih p lt hp (by omega)
    have hpow : b^j%d=b^i%d := by
      rw [show j=i+p*q by omega]
      exact period r i q (by omega)
    have hp' : (start b x j+j)%d = (start b x i+i)%d := by
      rw [sum,sum,Nat.mul_mod,Nat.mul_mod (b^i),hpow]
    have hf := congrArg (fun t => t%d) he
    simp only [Nat.mod_mod_of_dvd _ (covers hd hdm)] at hf
    have c : (start b x j+j)%d = (start b x j+i)%d :=
      hp'.trans (Nat.add_mod_eq_add_mod_right i hf)
    obtain ⟨w,hw⟩ := restore (by omega) c
    exact ⟨w,by omega⟩

/-- For k in any block of length lcm(1,...,m) starting at or beyond m,
the explicit offsets x*b^k-k permute all residue classes of that modulus. -/
theorem permutes {b x : Nat} (hb : 1 < b) (hx : 0 < x) (m K : Nat) (hk : m ≤ K) :
    ((List.range (periodMod m)).map (fun i => start b x (K+i) % periodMod m)).Perm
      (List.range (periodMod m)) := by
  let f := fun i => start b x (K+i) % periodMod m
  have distinct (i j : Nat) (lt : i < j) (hj : j < periodMod m) (eq : f i = f j) : False := by
    have l := recover hb hx (show m ≤ K+i by omega) (show K+i ≤ K+j by omega) eq
    have := Nat.le_of_dvd (show 0 < K+j-(K+i) by omega) l
    omega
  have nd : ((List.range (periodMod m)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne eq
    rw [List.mem_range] at hi hj
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact distinct i j lt hj eq
    · exact distinct j i gt hi eq.symm
  have sub : (List.range (periodMod m)).map f ⊆ List.range (periodMod m) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (Nat.mod_lt _ (periodMod_pos m))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro a
  refine ⟨fun h => sub h,fun h => ?_⟩
  by_cases q : a ∈ (List.range (periodMod m)).map f
  · exact q
  have nd' := List.nodup_cons.mpr (And.intro q nd)
  have t := nd'.length_le_of_subset (show a::(List.range (periodMod m)).map f ⊆
      List.range (periodMod m) from List.cons_subset.mpr ⟨h,sub⟩)
  simp at t
  omega

/-- A complete block of prescribed first hits, one in each residue class. -/
theorem balanced {b x : Nat} (hb : 1 < b) (hx : 0 < x) (m K : Nat)
    (hm : m ≤ K) (hk : 4 ≤ K) :
    ((List.range (periodMod m)).map (fun i => start b x (K+i) % periodMod m)).Perm
      (List.range (periodMod m)) ∧
      ∀ i < periodMod m, First b (start b x (K+i)) x (K+i) := by
  refine ⟨permutes hb hx m K hm,?_⟩
  intro i _
  have := size hb hx (show 4 ≤ K+i by omega)
  apply direct hb hx (by omega)
  unfold start
  omega

theorem solve {b y : Nat} (hb : 1 < b) (hy : 0 < y) (n m L : Nat) (hm : 0 < m) :
    ∃ k ≥ L, ∃ q, b^k*y = n+k+m*q := by
  let K := n+m+L+4
  have p := permutes hb hy m K (by unfold K; omega)
  have h := p.mem_iff.mpr (List.mem_range.mpr (Nat.mod_lt n (periodMod_pos m)))
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  have hh := congrArg (fun u => u % m) eq
  simp only [Nat.mod_mod_of_dvd _ (covers hm (Nat.le_refl m))] at hh
  have hk : n+L+4 ≤ K+i := by unfold K; omega
  have := size hb hy (show 4 ≤ K+i by omega)
  unfold start at hh
  obtain ⟨q,hq⟩ := restore (by omega) hh
  exact ⟨K+i,by omega,q,by omega⟩

/-- Every progression of offsets contains arbitrarily late first hits for any fixed positive seed. -/
theorem every_progression {b x : Nat} (hb : 1 < b) (hx : 0 < x)
    (n m L : Nat) (hm : 0 < m) :
    ∃ k ≥ L, ∃ q, L < n+m*q ∧ x < n+m*q ∧ b^k*x=n+m*q+k ∧ First b (n+m*q) x k := by
  obtain ⟨k,hk,q,e⟩ := solve hb hx n m (L+x+4) hm
  have := size hb hx (show 4 ≤ k by omega)
  exact ⟨k,by omega,q,by omega,by omega,by omega,direct hb hx (by omega) (by omega)⟩

def digit (b n x i : Nat) : Nat := (b*rumorSeq b n x i)/(n+i+1)

theorem digit_shift (b n x i : Nat) :
    digit b n x (i+1) = digit b (n+1) (b*x%(n+1)) i := by
  unfold digit
  rw [show i+1=1+i by omega,shift]
  have h : rumorSeq b n x 1 = b*x%(n+1) := by
    rw [rumorSeq,rumorSeq,Nat.add_comm 1]
  rw [h, show n+(1+i)+1=n+1+i+1 by omega]

theorem fst (b n x : Nat) : rumorSeq b n x 1 = b*x%(n+1) := by
  rw [rumorSeq,rumorSeq,Nat.add_comm 1]

theorem lift_prefix {b n x : Nat} (hb : 1 < b) (hx : x < n) (t r : Nat) :
    ∃ A < b^t,
      rumorSeq b (n+r*b^t) (x+r*A) t = rumorSeq b n x t ∧
      ∀ i < t, digit b (n+r*b^t) (x+r*A) i = digit b n x i := by
  induction t generalizing n x r with
  | zero => exact ⟨0,by simp,by simp [rumorSeq]⟩
  | succ t ih =>
    let d := b*x/(n+1)
    let y := b*x%(n+1)
    have hy : y < n+1 := Nat.mod_lt _ (by omega)
    obtain ⟨A,ha,hend,hd⟩ := ih hy (b*r)
    have de : b*x=y+(n+1)*d := (Nat.mod_add_div _ _).symm
    have db : d < b := by
      apply (Nat.div_lt_iff_lt_mul (show 0 < n+1 by omega)).mpr
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    let D := A+b^t*d
    let R := n+r*b^t.succ
    let X := x+r*D
    have row : R+1 = n+1+b*r*b^t := by
      unfold R
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm r b]
      omega
    have a : D < b^t.succ := by
      have h := Nat.mul_le_mul_left (b^t) (show d+1 ≤ b from db)
      rw [Nat.mul_succ] at h
      unfold D
      rw [Nat.pow_succ]
      omega
    have eq : b*X = y+b*r*A+(R+1)*d := by
      unfold X D
      rw [Nat.mul_add r, Nat.mul_add b, Nat.mul_add b, de, row,
        Nat.add_mul (n+1) (b*r*b^t) d, ← Nat.mul_assoc b r A,
        ← Nat.mul_assoc b r (b^t*d), Nat.mul_assoc (b*r) (b^t) d]
      omega
    have l : y+b*r*A < R+1 := by
      rw [row]
      have := Nat.mul_le_mul_left (b*r) (Nat.le_of_lt ha)
      omega
    have step : b*X%(R+1) = y+b*r*A := by
      rw [eq,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]
    refine ⟨D,a,?_,?_⟩
    · change rumorSeq b R X (t+1) = _
      rw [Nat.add_comm t 1,shift,shift b n x 1 t, fst,fst,step,row]
      exact hend
    · intro i hi
      cases i with
      | zero =>
        change b*X/(R+1) = d
        rw [eq, Nat.add_comm, Nat.mul_add_div (by omega : 0 < R+1), Nat.div_eq_of_lt l,Nat.add_zero]
      | succ i =>
        change digit b R X (i+1) = _
        rw [digit_shift,digit_shift,step,row]
        exact hd i (by omega)

theorem first_after {b n x t k : Nat} (hy : rumorSeq b n x t ≠ 0)
    (h : First b (n+t) (rumorSeq b n x t) k) : First b n x (t+k) := by
  constructor
  · rw [shift]
    exact h.1
  · intro j hj hz
    by_cases e : t ≤ j
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [shift] at hz
      exact h.2 a (by omega) hz
    · have stay (i : Nat) (hi : j ≤ i) : rumorSeq b n x i = 0 := by
        induction hi with
        | refl => exact hz
        | step _ ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]
      exact hy (stay _ (by omega))

/-- For every live finite prefix and modulus m, another start in the same
two residue classes has the same digits and endpoint and then dies. -/
theorem terminating_copy {b n x t : Nat} (hb : 1 < b) (hx : x < n)
    (hy : 0 < rumorSeq b n x t) (m L : Nat) (hm : 0 < m) :
    ∃ N > L, ∃ X < N, ∃ k ≥ L,
      N % m = n % m ∧ X % m = x % m ∧
      (∀ i < t, digit b N X i = digit b n x i) ∧
      rumorSeq b N X t = rumorSeq b n x t ∧
      First b N X (t+k) := by
  obtain ⟨k,hk,q,large,_,_,hd⟩ := every_progression hb hy (n+t) (m*b^t) (L+t)
    (Nat.mul_pos hm (Nat.pow_pos (by omega)))
  let r := m*q
  obtain ⟨A,ha,hend,hword⟩ := lift_prefix hb hx t r
  have row : n+t+m*b^t*q=n+r*b^t+t := by
    unfold r
    rw [Nat.mul_right_comm m]
    omega
  rw [row] at hd large
  have eq (u v : Nat) : (u+r*v)%m=u%m := by
    unfold r
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have le := Nat.mul_le_mul_left r (Nat.le_of_lt ha)
  refine ⟨n+r*b^t,by omega,x+r*A,by omega,k,by omega,eq _ _,eq _ _,hword,hend,?_⟩
  apply first_after (t:=t)
  · rw [hend]
    exact Nat.ne_of_gt hy
  · rw [hend]
    exact hd

end RumorDense
#print axioms RumorDense.every_progression
#print axioms RumorDense.terminating_copy
#print axioms RumorDense.balanced
