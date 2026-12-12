import Std

/-!
# An optimal bound for small offsets in the binary rumor sequence

See the proposed finite step of @bobcy2015 in lefttosolve2/open-math-agents
pull request 227007. This standalone file proves its bound and exhibits
a seed attaining it. The statement's recurrence is by @bear20252026.
Run independently on Lean 4.33.1. The only computations use the kernel.
-/
namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

open OMA.S_oeis_a177356
namespace RumorSharp

theorem shift (n x a k : Nat) :
    rumorSeq 2 n x (a+k) = rumorSeq 2 (n+a) (rumorSeq 2 n x a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq]
    congr 1
    omega

theorem stays {n x i : Nat} (h : rumorSeq 2 n x i = 0) (k : Nat) (hk : i ≤ k) :
    rumorSeq 2 n x k = 0 := by
  induction hk with
  | refl => exact h
  | step _ ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]

def jump : Nat → Nat → Nat → Nat
  | 0, n, x => 2*x%(n+1)
  | j+1, n, x => jump j (n+2^j) (jump j n x)

theorem jump_spec (j n x : Nat) : jump j n x = rumorSeq 2 n x (2^j) := by
  induction j generalizing n x with
  | zero => simp [jump,rumorSeq,Nat.add_comm]
  | succ j ih => rw [jump, ih, ih, Nat.pow_succ, Nat.mul_two, shift]

def travel : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | j::js, n, x => travel js (n+2^j) (jump j n x)

theorem travel_spec (js : List Nat) (n x : Nat) :
    travel js n x = rumorSeq 2 n x (js.map (fun j => 2^j)).sum := by
  induction js generalizing n x with
  | nil => rfl
  | cons j js ih =>
    rw [travel,ih,jump_spec,List.map_cons,List.sum_cons,shift]

def cover (n y : Nat) : Nat → Bool
  | 0 => true
  | x+1 => let v := jump 9 n (x+1)
           (v == 0 || v == y) && cover n y x

theorem covered {n y t : Nat} (h : cover n y t = true) {x : Nat} (hx : x ≤ t) :
    rumorSeq 2 n x 512 = 0 ∨ rumorSeq 2 n x 512 = y := by
  by_cases e : x = 0
  · exact Or.inl (stays (n:=n) (x:=x) (i:=0) e 512 (by decide))
  rw [← show (2:Nat)^9 = 512 by decide]
  rw [← jump_spec]
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [cover,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    by_cases a : x = t+1
    · rw [a]; exact h.1
    exact ih h.2 (by omega)

set_option maxHeartbeats 20000000 in
theorem row53 : cover 53 0 53 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem row54 : cover 54 482 54 = true := by decide +kernel

theorem terminal : rumorSeq 2 566 482 11663 = 6115 := by
  have e : ([0,1,2,3,7,8,10,11,13].map (fun j : Nat => 2^j)).sum = 11663 := by decide
  rw [← e,← travel_spec]
  decide +kernel

theorem upper (n x : Nat) (hn : 1 ≤ n) (hu : n ≤ 54) (hx : x ≤ n) :
    ∃ k, k ≤ 12176 ∧ rumorSeq 2 n x k = 0 := by
  by_cases eq : n = 54
  · subst n
    rcases covered row54 hx with h | h
    · exact ⟨512,by decide,h⟩
    · refine ⟨12176,Nat.le_refl _,?_⟩
      change rumorSeq 2 54 x (512+(11663+1)) = 0
      rw [shift,h,rumorSeq,terminal]
  let a := 53-n
  have hh : n+a = 53 := by omega
  have bound : rumorSeq 2 n x a ≤ 53 := by
    cases ha : a with
    | zero => change x ≤ 53; omega
    | succ i =>
      rw [rumorSeq]
      have := Nat.mod_lt (2*rumorSeq 2 n x i) (Nat.succ_pos (i+n))
      rw [show i+1+n = (i+n).succ by omega]
      omega
  refine ⟨a+512,by omega,?_⟩
  rw [shift,hh]
  exact (covered row53 bound).elim id id

theorem sharp : rumorSeq 2 54 13 12176 = 0 ∧ ∀ j < 12176, rumorSeq 2 54 13 j ≠ 0 := by
  have a : rumorSeq 2 54 13 512 = 482 := by
    rw [← show (2:Nat)^9 = 512 by decide]
    rw [← jump_spec]
    decide +kernel
  have b : rumorSeq 2 54 13 12175 = 6115 := by
    change rumorSeq 2 54 13 (512+11663) = 6115
    rw [shift,a]
    exact terminal
  constructor
  · change rumorSeq 2 54 13 (12175+1) = 0
    rw [rumorSeq,b]
  · intro j hj hz
    have := stays hz 12175 (by omega)
    omega
end RumorSharp
#print axioms RumorSharp.upper
#print axioms RumorSharp.sharp
