import Std

set_option Elab.async false

/-!
# The rumor sequence conjecture through offset 1024

This is a partial result for OEIS A177356. The last theorem quantifies over
all natural starting values and all bases greater than one. Only the starting
offset is bounded. The separate theorem `Rumor.large` has no offset bound
and applies whenever the base exceeds the starting offset.

The recurrence below is the one in the Left to Solve statement by
@bear20252026, statements/oeis-a177356.lean, with Nat in place of ℕ.
This standalone file uses only the Lean standard library, version 4.33.1.

To check the file, run `lean -j1 Rumor1024.lean`. The arithmetic checks
take several minutes. They use reduction in Lean's kernel. No external
program or trusted computation is needed.

Argument:
* Restart an orbit at the first multiple M of b strictly above 1024.
  Its state there is divisible by b and smaller than M.
* Represent the possible states by the set bits of a natural number.
  Advance the set by jumps of lengths 1, 2, 4, ... . Drop zero and merge
  collisions by bitwise union. The theorem `sound` proves this is safe.
* The finite checks cover 2 through 1024. For larger bases the orbit
  necessarily hits zero upon reaching modulus b.
-/

namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)

end OMA.S_oeis_a177356
open OMA.S_oeis_a177356

namespace Rumor
def Dies (b n x : Nat) : Prop := ∃ k, rumorSeq b n x k = 0

theorem zero (b n : Nat) : Dies b n 0 := ⟨0,rfl⟩

theorem step (b n x k : Nat) :
    rumorSeq b n x (k+1) = rumorSeq b (n+1) (b*x%(n+1)) k := by
  induction k with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ k ih =>
    rw [rumorSeq, ih, rumorSeq]
    congr 1
    omega

theorem back {b n x : Nat} (h : Dies b (n+1) (b*x%(n+1))) : Dies b n x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, (step ..).trans hk⟩

theorem prev {b n : Nat} (h : ∀ x, x ≤ n+1 → Dies b (n+1) x) :
    ∀ x, Dies b n x := fun _ => back <| h _ (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))

theorem earlier {b N : Nat} (h : ∀ x, x ≤ N → Dies b N x) :
    ∀ n, n ≤ N → ∀ x, x ≤ n → Dies b n x := by
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    have h' := ih (n+1) (by rw [show n+1+d = n+d.succ from by omega]; exact h) (by omega)
    exact fun x _ => prev h' x

/-- Advance by 2^d ordinary steps with logarithmic recursion depth. -/
def jump (b : Nat) : Nat → Nat → Nat → Nat
  | 0, n, x => b*x%(n+1)
  | d+1, n, x => jump b d (n+2^d) (jump b d n x)
theorem fromJump {b e n x : Nat} (h : Dies b (n+2^e) (jump b e n x)) :
    Dies b n x := by
  induction e generalizing n x with
  | zero => exact back h
  | succ e ih =>
    rw [jump, Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at h
    exact ih (ih h)


/-- Use short straight-line blocks to reduce the kernel's memory footprint. -/
def fast (b : Nat) : Nat → Nat → Nat → Nat
  | 0, n, x => (b * x % (n + 1))
  | 1, n, x => (b * (b * x % (n + 1)) % ((n + 1) + 1))
  | 2, n, x => (b * (b * (b * (b * x % (n + 1)) % ((n + 1) + 1)) % ((n + 2) + 1)) % (((n + 2) + 1) + 1))
  | 3, n, x => (b * (b * (b * (b * (b * (b * (b * (b * x % (n + 1)) % ((n + 1) + 1)) % ((n + 2) + 1)) % (((n + 2) + 1) + 1)) % ((n + 4) + 1)) % (((n + 4) + 1) + 1)) % (((n + 4) + 2) + 1)) % ((((n + 4) + 2) + 1) + 1))
  | 4, n, x => (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * x % (n + 1)) % ((n + 1) + 1)) % ((n + 2) + 1)) % (((n + 2) + 1) + 1)) % ((n + 4) + 1)) % (((n + 4) + 1) + 1)) % (((n + 4) + 2) + 1)) % ((((n + 4) + 2) + 1) + 1)) % ((n + 8) + 1)) % (((n + 8) + 1) + 1)) % (((n + 8) + 2) + 1)) % ((((n + 8) + 2) + 1) + 1)) % (((n + 8) + 4) + 1)) % ((((n + 8) + 4) + 1) + 1)) % ((((n + 8) + 4) + 2) + 1)) % (((((n + 8) + 4) + 2) + 1) + 1))
  | 5, n, x => (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * (b * x % (n + 1)) % ((n + 1) + 1)) % ((n + 2) + 1)) % (((n + 2) + 1) + 1)) % ((n + 4) + 1)) % (((n + 4) + 1) + 1)) % (((n + 4) + 2) + 1)) % ((((n + 4) + 2) + 1) + 1)) % ((n + 8) + 1)) % (((n + 8) + 1) + 1)) % (((n + 8) + 2) + 1)) % ((((n + 8) + 2) + 1) + 1)) % (((n + 8) + 4) + 1)) % ((((n + 8) + 4) + 1) + 1)) % ((((n + 8) + 4) + 2) + 1)) % (((((n + 8) + 4) + 2) + 1) + 1)) % ((n + 16) + 1)) % (((n + 16) + 1) + 1)) % (((n + 16) + 2) + 1)) % ((((n + 16) + 2) + 1) + 1)) % (((n + 16) + 4) + 1)) % ((((n + 16) + 4) + 1) + 1)) % ((((n + 16) + 4) + 2) + 1)) % (((((n + 16) + 4) + 2) + 1) + 1)) % (((n + 16) + 8) + 1)) % ((((n + 16) + 8) + 1) + 1)) % ((((n + 16) + 8) + 2) + 1)) % (((((n + 16) + 8) + 2) + 1) + 1)) % ((((n + 16) + 8) + 4) + 1)) % (((((n + 16) + 8) + 4) + 1) + 1)) % (((((n + 16) + 8) + 4) + 2) + 1)) % ((((((n + 16) + 8) + 4) + 2) + 1) + 1))
  | d+6, n, x => fast b (d+5) (n+2^(d+5)) (fast b (d+5) n x)

theorem fast_eq (b d n x : Nat) : fast b d n x = jump b d n x := by
  induction d generalizing n x with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
    rw [fast, jump, ih, ih]

/-- Move every active bit in the given interval forward, omitting zero. -/
def scan (b n d : Nat) : Nat → Nat → Nat → Nat
  | 0, off, s => if s = 0 then 0 else
    let y := fast b d n off
    if y = 0 then 0 else 2^y
  | w+1, off, s => if s = 0 then 0 else
    let half := 2^w
    (scan b n d w off (s % 2^half)) ||| (scan b n d w (off+half) (s >>> half))

theorem scan_hit {b n d w off s i : Nat} (hi : i < 2^w) (hs : s.testBit i = true) :
    let y := jump b d n (off+i)
    y = 0 ∨ (scan b n d w off s).testBit y = true := by
  induction w generalizing off s i with
  | zero =>
    have hi' : i = 0 := by omega
    subst i
    have h : s ≠ 0 := by intro h; simp [h] at hs
    simp only [Nat.add_zero, scan, if_neg h, fast_eq]
    by_cases hy : jump b d n off = 0
    · exact .inl hy
    · right; simp [hy]
  | succ w ih =>
    have h : s ≠ 0 := by intro h; simp [h] at hs
    simp only [scan, if_neg h, Nat.testBit_or, Bool.or_eq_true]
    by_cases hl : i < 2^w
    · have hh := ih (off:=off) (s:=s % 2^(2^w)) hl (by simp [Nat.testBit_mod_two_pow,hl,hs])
      exact hh.imp_right Or.inl
    · rw [Nat.pow_succ, Nat.mul_two] at hi
      have hh := ih (off:=off+2^w) (s:=s >>> 2^w) (i:=i-2^w) (by omega)
        (by rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega)]; exact hs)
      dsimp only at hh
      rw [show off + 2^w + (i-2^w) = off+i by omega] at hh
      exact hh.imp_right Or.inr

def verified (b w : Nat) : List Nat → Nat → Nat → Bool
  | [], _, s => s == 0
  | d :: ds, n, s => verified b w ds (n+2^d) (scan b n d w 0 s)

/-- If the final mask is empty, each state covered by the input mask dies. -/
theorem sound {b w n s x : Nat} {ds : List Nat} (hv : verified b w ds n s = true)
    (hb : n + (ds.map (fun d => 2^d)).sum ≤ 2^w)
    (hx : x ≤ n) (hs : s.testBit x = true) (hlt : x < 2^w) : Dies b n x := by
  induction ds generalizing n s x with
  | nil => simp [verified] at hv; simp [hv] at hs
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at hb
    have h := scan_hit (b:=b) (n:=n) (d:=d) (off:=0) hlt hs
    simp only [Nat.zero_add] at h
    apply fromJump (e:=d)
    cases h with
    | inl h0 => rw [h0]; exact zero ..
    | inr h1 =>
      have bound : jump b d n x < n + 2^d := by
        clear hv hb hx hs hlt h1 ih
        induction d generalizing n x with
        | zero => exact Nat.mod_lt _ (Nat.succ_pos _)
        | succ d jh =>
          rw [jump, Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
          exact jh
      exact ih (n:=n+2^d) (s:=scan b n d w 0 s) hv (by omega) (by omega) h1 (by omega)

/-- If all multiples of b in row M die, all earlier rows die. -/
theorem row {b M : Nat} (hb : b ∣ M) (hm : 0 < M)
    (h : ∀ x < M, b ∣ x → Dies b M x) :
    ∀ n < M, ∀ z, Dies b n z := by
  cases M with
  | zero => omega
  | succ N =>
    have ok : ∀ x, Dies b N x := fun x =>
      back (h _ (Nat.mod_lt _ hm) (Nat.dvd_mod_iff hb |>.mpr (Nat.dvd_mul_right b x)))
    intro n hn z
    by_cases e : n = N
    · exact e.symm ▸ ok z
    · exact prev (earlier (b:=b) (N:=N) (fun x _ => ok x) (n+1) (by omega)) z

theorem large {b n : Nat} (hb : 0 < b) (hn : n < b) (z : Nat) : Dies b n z := by
  apply row (Nat.dvd_refl b) hb _ n hn z
  intro x hx hd
  have : x = 0 := by
    by_cases h : x = 0
    · exact h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    omega
  rw [this]
  exact zero ..

def multiples (b : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => (multiples b t) ||| (2^(b*t))

theorem multiples_ok {b x t : Nat} (hx : x < b*t) (hd : b ∣ x) :
    (multiples b t).testBit x = true := by
  obtain ⟨j,rfl⟩ := hd
  have hj : j < t := Nat.lt_of_mul_lt_mul_left hx
  clear hx
  induction t with
  | zero => omega
  | succ t ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true]
    by_cases he : j = t
    · right; simp [he]
    · left; exact ih (by omega)

def passes (b t : Nat) : Bool :=
  verified b 20 (List.range 19) (b*t) (multiples b t)

theorem pass_sound {b N t : Nat} (h : N < b*t) (hm : b*t ≤ 2^19)
    (hc : passes b t = true) : ∀ n ≤ N, ∀ z, Dies b n z := by
  intro n hn z
  apply row (Nat.dvd_mul_right b t) (by omega) _ n (by omega) z
  intro x hx hd
  exact sound (s:=multiples b t) (ds:=List.range 19) (w:=20) hc (by
    have : (List.map (fun d : Nat => 2^d) (List.range 19)).sum = 524287 := by decide
    omega) (Nat.le_of_lt hx) (multiples_ok hx hd) (by omega)
end Rumor
namespace Rumor

/-- Check k consecutive bases, starting at a. -/
def block : Nat → Nat → Bool
  | 0, _ => true
  | k+1, a =>
    let b := a+k
    let t := 1024/b+1
    (decide (1024 < b*t) && decide (b*t ≤ 2^19) && passes b t) && block k a

theorem block_spec {a k : Nat} (h : block k a = true) (b : Nat)
    (h₁ : a ≤ b) (h₂ : b < a+k) : ∀ n ≤ 1024, ∀ z, Dies b n z := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [block, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : b = a+k
    · subst b
      exact pass_sound h.1.1.1 h.1.1.2 h.1.2
    · exact ih h.2 (by omega)

theorem combine {a j k : Nat} (ha : block j a = true)
    (hb : block k (a+j) = true) : block (j+k) a = true := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [block, Bool.and_eq_true] at hb
    rw [Nat.add_succ, block, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨hb.1, ih hb.2⟩

structure Batch (k a : Nat) : Prop where
  ok : block k a = true

theorem glue {a j k : Nat} (ha : Batch j a)
    (hb : Batch k (a+j)) : Batch (j+k) a := ⟨combine ha.ok hb.ok⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_2 : block 1 2 = true := by decide +kernel

theorem chunk_2 : Batch 1 2 := ⟨part_2⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_3 : block 1 3 = true := by decide +kernel

theorem chunk_3 : Batch 1 3 := ⟨part_3⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_4 : block 3 4 = true := by decide +kernel

theorem chunk_4 : Batch 3 4 := ⟨part_4⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_7 : block 2 7 = true := by decide +kernel

theorem chunk_7 : Batch 2 7 := ⟨part_7⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_9 : block 1 9 = true := by decide +kernel

theorem chunk_9 : Batch 1 9 := ⟨part_9⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_10 : block 3 10 = true := by decide +kernel

theorem chunk_10 : Batch 3 10 := ⟨part_10⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_13 : block 1 13 = true := by decide +kernel

theorem chunk_13 : Batch 1 13 := ⟨part_13⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_14 : block 5 14 = true := by decide +kernel

theorem chunk_14 : Batch 5 14 := ⟨part_14⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_19 : block 4 19 = true := by decide +kernel

theorem chunk_19 : Batch 4 19 := ⟨part_19⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_23 : block 6 23 = true := by decide +kernel

theorem chunk_23 : Batch 6 23 := ⟨part_23⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_29 : block 2 29 = true := by decide +kernel

theorem chunk_29 : Batch 2 29 := ⟨part_29⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_31 : block 7 31 = true := by decide +kernel

theorem chunk_31 : Batch 7 31 := ⟨part_31⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_38 : block 6 38 = true := by decide +kernel

theorem chunk_38 : Batch 6 38 := ⟨part_38⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_44 : block 9 44 = true := by decide +kernel

theorem chunk_44 : Batch 9 44 := ⟨part_44⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_53 : block 8 53 = true := by decide +kernel

theorem chunk_53 : Batch 8 53 := ⟨part_53⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_61 : block 6 61 = true := by decide +kernel

theorem chunk_61 : Batch 6 61 := ⟨part_61⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_67 : block 1 67 = true := by decide +kernel

theorem chunk_67 : Batch 1 67 := ⟨part_67⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_68 : block 5 68 = true := by decide +kernel

theorem chunk_68 : Batch 5 68 := ⟨part_68⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_73 : block 5 73 = true := by decide +kernel

theorem chunk_73 : Batch 5 73 := ⟨part_73⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_78 : block 11 78 = true := by decide +kernel

theorem chunk_78 : Batch 11 78 := ⟨part_78⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_89 : block 12 89 = true := by decide +kernel

theorem chunk_89 : Batch 12 89 := ⟨part_89⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_101 : block 6 101 = true := by decide +kernel

theorem chunk_101 : Batch 6 101 := ⟨part_101⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_107 : block 9 107 = true := by decide +kernel

theorem chunk_107 : Batch 9 107 := ⟨part_107⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_116 : block 20 116 = true := by decide +kernel

theorem chunk_116 : Batch 20 116 := ⟨part_116⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_136 : block 6 136 = true := by decide +kernel

theorem chunk_136 : Batch 6 136 := ⟨part_136⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_142 : block 11 142 = true := by decide +kernel

theorem chunk_142 : Batch 11 142 := ⟨part_142⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_153 : block 10 153 = true := by decide +kernel

theorem chunk_153 : Batch 10 153 := ⟨part_153⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_163 : block 16 163 = true := by decide +kernel

theorem chunk_163 : Batch 16 163 := ⟨part_163⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_179 : block 14 179 = true := by decide +kernel

theorem chunk_179 : Batch 14 179 := ⟨part_179⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_193 : block 6 193 = true := by decide +kernel

theorem chunk_193 : Batch 6 193 := ⟨part_193⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_199 : block 10 199 = true := by decide +kernel

theorem chunk_199 : Batch 10 199 := ⟨part_199⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_209 : block 17 209 = true := by decide +kernel

theorem chunk_209 : Batch 17 209 := ⟨part_209⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_226 : block 16 226 = true := by decide +kernel

theorem chunk_226 : Batch 16 226 := ⟨part_226⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_242 : block 27 242 = true := by decide +kernel

theorem chunk_242 : Batch 27 242 := ⟨part_242⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_269 : block 1 269 = true := by decide +kernel

theorem chunk_269 : Batch 1 269 := ⟨part_269⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_270 : block 11 270 = true := by decide +kernel

theorem chunk_270 : Batch 11 270 := ⟨part_270⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_281 : block 26 281 = true := by decide +kernel

theorem chunk_281 : Batch 26 281 := ⟨part_281⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_307 : block 11 307 = true := by decide +kernel

theorem chunk_307 : Batch 11 307 := ⟨part_307⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_318 : block 24 318 = true := by decide +kernel

theorem chunk_318 : Batch 24 318 := ⟨part_318⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_342 : block 17 342 = true := by decide +kernel

theorem chunk_342 : Batch 17 342 := ⟨part_342⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_359 : block 1 359 = true := by decide +kernel

theorem chunk_359 : Batch 1 359 := ⟨part_359⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_360 : block 26 360 = true := by decide +kernel

theorem chunk_360 : Batch 26 360 := ⟨part_360⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_386 : block 12 386 = true := by decide +kernel

theorem chunk_386 : Batch 12 386 := ⟨part_386⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_398 : block 29 398 = true := by decide +kernel

theorem chunk_398 : Batch 29 398 := ⟨part_398⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_427 : block 25 427 = true := by decide +kernel

theorem chunk_427 : Batch 25 427 := ⟨part_427⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_452 : block 9 452 = true := by decide +kernel

theorem chunk_452 : Batch 9 452 := ⟨part_452⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_461 : block 6 461 = true := by decide +kernel

theorem chunk_461 : Batch 6 461 := ⟨part_461⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_467 : block 1 467 = true := by decide +kernel

theorem chunk_467 : Batch 1 467 := ⟨part_467⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_468 : block 19 468 = true := by decide +kernel

theorem chunk_468 : Batch 19 468 := ⟨part_468⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_487 : block 21 487 = true := by decide +kernel

theorem chunk_487 : Batch 21 487 := ⟨part_487⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_508 : block 36 508 = true := by decide +kernel

theorem chunk_508 : Batch 36 508 := ⟨part_508⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_544 : block 36 544 = true := by decide +kernel

theorem chunk_544 : Batch 36 544 := ⟨part_544⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_580 : block 36 580 = true := by decide +kernel

theorem chunk_580 : Batch 36 580 := ⟨part_580⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_616 : block 18 616 = true := by decide +kernel

theorem chunk_616 : Batch 18 616 := ⟨part_616⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_634 : block 27 634 = true := by decide +kernel

theorem chunk_634 : Batch 27 634 := ⟨part_634⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_661 : block 36 661 = true := by decide +kernel

theorem chunk_661 : Batch 36 661 := ⟨part_661⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_697 : block 36 697 = true := by decide +kernel

theorem chunk_697 : Batch 36 697 := ⟨part_697⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_733 : block 36 733 = true := by decide +kernel

theorem chunk_733 : Batch 36 733 := ⟨part_733⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_769 : block 36 769 = true := by decide +kernel

theorem chunk_769 : Batch 36 769 := ⟨part_769⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_805 : block 22 805 = true := by decide +kernel

theorem chunk_805 : Batch 22 805 := ⟨part_805⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_827 : block 1 827 = true := by decide +kernel

theorem chunk_827 : Batch 1 827 := ⟨part_827⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_828 : block 31 828 = true := by decide +kernel

theorem chunk_828 : Batch 31 828 := ⟨part_828⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_859 : block 1 859 = true := by decide +kernel

theorem chunk_859 : Batch 1 859 := ⟨part_859⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_860 : block 36 860 = true := by decide +kernel

theorem chunk_860 : Batch 36 860 := ⟨part_860⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_896 : block 23 896 = true := by decide +kernel

theorem chunk_896 : Batch 23 896 := ⟨part_896⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_919 : block 36 919 = true := by decide +kernel

theorem chunk_919 : Batch 36 919 := ⟨part_919⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_955 : block 36 955 = true := by decide +kernel

theorem chunk_955 : Batch 36 955 := ⟨part_955⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_991 : block 15 991 = true := by decide +kernel

theorem chunk_991 : Batch 15 991 := ⟨part_991⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_1006 : block 1 1006 = true := by decide +kernel

theorem chunk_1006 : Batch 1 1006 := ⟨part_1006⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_1007 : block 16 1007 = true := by decide +kernel

theorem chunk_1007 : Batch 16 1007 := ⟨part_1007⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem part_1023 : block 2 1023 = true := by decide +kernel

theorem chunk_1023 : Batch 2 1023 := ⟨part_1023⟩

theorem allChecks : Batch 1023 2 :=
  (glue
    (glue
      (glue
        (glue
          (glue
            (glue chunk_2 chunk_3)
            (glue chunk_4 chunk_7))
          (glue
            (glue chunk_9 chunk_10)
            (glue chunk_13 chunk_14)))
        (glue
          (glue
            (glue chunk_19 chunk_23)
            (glue chunk_29 chunk_31))
          (glue
            (glue chunk_38 chunk_44)
            (glue
              chunk_53
              (glue chunk_61 chunk_67)))))
      (glue
        (glue
          (glue
            (glue chunk_68 chunk_73)
            (glue chunk_78 chunk_89))
          (glue
            (glue chunk_101 chunk_107)
            (glue
              chunk_116
              (glue chunk_136 chunk_142))))
        (glue
          (glue
            (glue chunk_153 chunk_163)
            (glue chunk_179 chunk_193))
          (glue
            (glue chunk_199 chunk_209)
            (glue
              chunk_226
              (glue chunk_242 chunk_269))))))
    (glue
      (glue
        (glue
          (glue
            (glue chunk_270 chunk_281)
            (glue chunk_307 chunk_318))
          (glue
            (glue chunk_342 chunk_359)
            (glue
              chunk_360
              (glue chunk_386 chunk_398))))
        (glue
          (glue
            (glue chunk_427 chunk_452)
            (glue chunk_461 chunk_467))
          (glue
            (glue chunk_468 chunk_487)
            (glue
              chunk_508
              (glue chunk_544 chunk_580)))))
      (glue
        (glue
          (glue
            (glue chunk_616 chunk_634)
            (glue chunk_661 chunk_697))
          (glue
            (glue chunk_733 chunk_769)
            (glue
              chunk_805
              (glue chunk_827 chunk_828))))
        (glue
          (glue
            (glue chunk_859 chunk_860)
            (glue chunk_896 chunk_919))
          (glue
            (glue chunk_955 chunk_991)
            (glue
              chunk_1006
              (glue chunk_1007 chunk_1023)))))))

/-- A bounded-offset case of the conjecture for arbitrary bases and seeds. -/
theorem through1024 (b n z : Nat) (hb : 1 < b) (hn : n ≤ 1024) :
    ∃ k, rumorSeq b n z k = 0 := by
  by_cases h : b ≤ 1024
  · exact block_spec allChecks.ok b hb (by omega) n hn z
  · exact large (by omega) (by omega) z

end Rumor

#print axioms Rumor.through1024
