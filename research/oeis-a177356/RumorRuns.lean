import Std

/-!
# Rumor sequences and run lengths
For a word d₁,...,dₖ in base b, Fits means that its weighted sum
∑ (n+j) dⱼ / b^j equals x. It uses integer carries with no greedy
restriction. Safe tests only the lengths of runs of the maximal digit.
The theorem criterion gives an equivalence at every normalized state.
No bounded computation is used in this file.

The recurrence is from statements/oeis-a177356.lean by @bear20252026
on Left to Solve. Check this file independently with Lean 4.33.1.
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

def run (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => if d = b-1 then run b ds + 1 else 0

def H (b n : Nat) := (b-1)*n + b
def D (b n x : Nat) := H b n - (b-1)*x
def Short (b n : Nat) (ds : List Nat) := b^(run b ds + 1) < H b (n + run b ds)

def Safe (b : Nat) : Nat → List Nat → Prop
  | n, [] => Short b n []
  | n, d :: ds => Short b n (d :: ds) ∧ Safe b (n+1) ds

theorem cap {b n x : Nat} {ds : List Nat} (hb : 1 < b) (h : Fits b n x ds) :
    x ≤ n+1 := by
  induction ds generalizing n x with
  | nil => simp [Fits] at h; omega
  | cons d ds ih =>
    obtain ⟨hd,y,he,hy⟩ := h
    have := ih hy
    have hle := Nat.mul_le_mul_left (n+1) (show d ≤ b-1 by omega)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (n+1) b] at hle
    have hh := Nat.le_mul_of_pos_left (n+1) (show 0 < b by omega)
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_succ]
    omega

theorem deficit_step {b n x y : Nat} (hb : 1 < b)
    (he : b*x = y + (n+1)*(b-1)) : D b (n+1) y = b*D b n x := by
  have hh : b * H b n = H b (n+1) + (b-1)*((n+1)*(b-1)) := by
    have e : (n+1)*(b-1) = b*n+b-(n+1) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (n+1) b, Nat.mul_succ]
    unfold H
    rw [e, Nat.mul_sub, Nat.mul_add (b-1) (b*n), Nat.mul_add b, Nat.mul_succ (b-1)]
    rw [Nat.mul_left_comm b (b-1) n, Nat.sub_mul b 1 b, Nat.one_mul]
    have h1 := Nat.mul_le_mul_left (b-1) (show n+1 ≤ b*n+b by
      rw [← Nat.mul_succ]
      exact Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.mul_succ (b-1), Nat.mul_add (b-1) (b*n)] at h1
    have h2 := Nat.le_mul_of_pos_left b (show b > 0 by omega)
    rw [Nat.sub_mul b 1 b, Nat.one_mul] at h1
    omega
  unfold D
  rw [Nat.mul_sub,hh,Nat.mul_left_comm b (b-1) x,he,Nat.mul_add (b-1) y]
  omega

theorem run_bound {b n x : Nat} {ds : List Nat} (hb : 1 < b) (h : Fits b n x ds) :
    b^run b ds * D b n x ≤ H b (n+run b ds) ∧
    H b (n+run b ds) ≤ b^(run b ds+1)*D b n x := by
  have stop {n x : Nat} {ds : List Nat} (hz : run b ds = 0) (hs : b*x ≤ H b n) :
      b^run b ds * D b n x ≤ H b (n+run b ds) ∧
      H b (n+run b ds) ≤ b^(run b ds+1)*D b n x := by
    simp only [hz, Nat.zero_add, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.add_zero,D]
    have := Nat.mul_le_mul_left (b-1) hs
    rw [Nat.mul_left_comm (b-1) b x,Nat.sub_mul b 1 (H b n), Nat.one_mul] at this
    rw [Nat.mul_sub]
    have h3 := Nat.le_mul_of_pos_left (H b n) (show b > 0 by omega)
    omega
  induction ds generalizing n x with
  | nil =>
    apply stop rfl
    simp [Fits] at h
    simp [h]
  | cons d ds ih =>
    obtain ⟨hd,y,he,hy⟩ := h
    by_cases e : d = b-1
    · subst d
      have hi := ih hy
      rw [deficit_step hb he, ← Nat.mul_assoc, ← Nat.mul_assoc (b^(run b ds+1)),
        ← Nat.pow_succ, ← Nat.pow_succ, show n+1+run b ds = n+(run b ds+1) by omega] at hi
      rw [run, if_pos rfl]; exact hi
    · apply stop (by simp [run,e])
      have hle := Nat.mul_le_mul_left (n+1) (show d+1 ≤ b-1 by omega)
      rw [Nat.mul_succ, Nat.mul_comm (n+1) (b-1), Nat.mul_succ] at hle
      have := cap hb hy
      unfold H
      omega

theorem safe_of_small {b n x : Nat} {ds : List Nat} (hb : 1 < b) (hx : x < n)
    (h : Fits b n x ds) : Short b n ds := by
  have hd : b < D b n x := by
    have := Nat.mul_lt_mul_of_pos_left hx (show b-1 > 0 by omega)
    unfold D H
    omega
  unfold Short
  rw [Nat.pow_succ]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hd (Nat.pow_pos (by omega)))
    (run_bound hb h).1

theorem safe_bound {b n x : Nat} {ds : List Nat} (hb : 1 < b) (hs : Short b n ds)
    (h : Fits b n x ds) : x ≤ n := by
  by_cases hx : n < x
  · have hd : D b n x ≤ 1 := by
      have := Nat.mul_le_mul_left (b-1) hx
      rw [Nat.mul_succ] at this
      unfold D H
      omega
    have he := Nat.mul_le_mul_left (b^(run b ds+1)) hd
    rw [Nat.mul_one] at he
    exact False.elim (Nat.not_le_of_lt hs (Nat.le_trans (run_bound hb h).2 he))
  · omega

theorem shift (b n x k : Nat) :
    rumorSeq b n x (k+1) = rumorSeq b (n+1) (b*x%(n+1)) k := by
  induction k with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ k ih => rw [rumorSeq, ih, rumorSeq]; congr 1; omega

theorem from_short {b n x : Nat} {ds : List Nat} (hb : 1 < b)
    (h : Fits b n x ds) (hs : Safe b n ds) : ∃ k, rumorSeq b n x k = 0 := by
  induction ds generalizing n x with
  | nil => exact ⟨0,h⟩
  | cons d ds ih =>
    obtain ⟨_,y,he,hy⟩ := h
    have hk : Safe b (n+1) ds := hs.2
    have hshort : Short b (n+1) ds := by
      cases ds with
      | nil => exact hk
      | cons => exact hk.1
    have hle := safe_bound hb hshort hy
    have hr : b*x%(n+1) = y%(n+1) := by rw [he,Nat.add_mul_mod_self_left]
    by_cases eq : y = n+1
    · refine ⟨1,?_⟩
      rw [shift,hr,eq,Nat.mod_self]; rfl
    obtain ⟨k,hk'⟩ := ih hy hk
    exact ⟨k+1,by rw [shift,hr,Nat.mod_eq_of_lt (by omega : y < n+1)]; exact hk'⟩

theorem criterion {b n x : Nat} (hb : 1 < b) (hx : x < n) :
    (∃ k, rumorSeq b n x k = 0) ↔ (∃ ds, Fits b n x ds ∧ Safe b n ds) := by
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing n x with
    | zero =>
      have h : Fits b n x [] := hk
      exact ⟨[],h,safe_of_small hb hx h⟩
    | succ k ih =>
      rw [shift] at hk
      obtain ⟨ds,hd,hs⟩ := ih (Nat.mod_lt _ (Nat.succ_pos _)) hk
      have h : Fits b n x (b*x/(n+1) :: ds) := by
        refine ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ?_,_,
          (Nat.mod_add_div _ _).symm,hd⟩
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact ⟨_,h,safe_of_small hb hx h,hs⟩
  · rintro ⟨ds,h,hs⟩
    exact from_short hb h hs
end RumorRuns
#print axioms RumorRuns.criterion
