import Std

/-! A counterexample to the necessity direction of OEIS A402915.
Every computation below uses kernel reduction, without native_decide. -/
namespace Polyomino

abbrev Point := Int × Int

def adjacent (p q : Point) : Bool :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs == 1

/-- A nonempty edge-connected shape, exhibited in reverse growth order. -/
inductive Grows : List Point → Prop where
  | start (x : Point) : Grows [x]
  | add {x : Point} {xs : List Point} (h : Grows xs)
      (edge : ∃ y ∈ xs, adjacent x y = true) : Grows (x :: xs)

def check : List Point → Bool
  | [] => false
  | [_] => true
  | x :: y :: ys => (y :: ys).any (adjacent x) && check (y :: ys)

theorem grows {xs} (h : check xs = true) : Grows xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact .start x
    | cons y ys =>
      rw [check, Bool.and_eq_true] at h
      exact .add (ih h.2) (List.any_eq_true.mp h.1)

def Shape (n : Nat) (s : List Point) : Prop :=
  s.length = n ∧ s.Nodup ∧ Grows s

def diff (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- The ordered pairs retain multiplicities, including the zero shift. -/
def differences (s : List Point) : List Point :=
  s.flatMap fun p => s.map (diff p)

def cov (s : List Point) (v : Point) : Nat := (differences s).count v

def P : List Point := [
  (20,0), (19,0), (19,2), (18,0), (18,2), (17,0), (17,2),
  (18,1), (16,0), (16,2), (17,1), (15,0), (16,1), (14,0),
  (15,1), (13,0), (14,1), (13,1), (12,1), (11,1), (12,2),
  (11,2), (10,2), (9,0), (9,2), (8,0), (8,2), (7,0),
  (7,2), (7,1), (6,1), (5,1), (5,0), (4,0), (3,0),
  (3,1), (2,1), (1,1), (2,2), (1,2), (0,2)]

def Q : List Point := [
  (20,0), (19,0), (19,2), (18,0), (18,2), (17,2), (18,1),
  (17,1), (16,1), (16,0), (15,0), (14,0), (14,1), (13,1),
  (12,1), (12,2), (11,2), (10,0), (10,2), (9,0), (9,2),
  (8,0), (8,2), (7,0), (7,2), (8,1), (6,0), (7,1),
  (5,0), (6,1), (4,0), (5,1), (3,0), (4,1), (3,1),
  (2,1), (3,2), (1,1), (2,2), (1,2), (0,2)]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem pairShapes : Shape 41 P ∧ Shape 41 Q := by
  constructor <;> exact ⟨rfl, by decide +kernel, grows (by decide +kernel)⟩

/-- Radix passes are used only to exhibit a permutation. No injectivity of
the key, ordering property or a priori bound on the shifts is assumed. -/
def bit (k : Nat) (p : Point) : Bool :=
  ((p.1 + 20).toNat * 5 + (p.2 + 2).toNat).testBit k

def passes (s : List Point) : Nat → List Point
  | 0 => s
  | k+1 =>
    let t := passes s k
    t.filter (bit k) ++ t.filter (fun x => !bit k x)

theorem rearrange (s : List Point) (k : Nat) : (passes s k).Perm s := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (List.filter_append_perm (bit k) (passes s k)).trans ih

theorem identical (v : Point) : cov P v = cov Q v := by
  have e : passes (differences P) 8 = passes (differences Q) 8 := by decide +kernel
  unfold cov
  rw [← (rearrange (differences P) 8).count_eq,
      ← (rearrange (differences Q) 8).count_eq, e]

def move (neg : Bool) (t p : Point) : Point :=
  if neg then diff t p else (t.1 + p.1, t.2 + p.2)

/-- A finite certificate excludes every possible image of the anchor (0,2). -/
def excludes (neg : Bool) : Bool :=
  Q.all fun q =>
    let t := if neg then (q.1, q.2 + 2) else (q.1, q.2 - 2)
    P.any fun p => !(Q.contains (move neg t p))

theorem distinct (neg : Bool) (t : Point) : ¬ ∀ p ∈ P, move neg t p ∈ Q := by
  intro h
  have ha := h (0,2) (by decide +kernel)
  have hc : excludes neg = true := by cases neg <;> decide +kernel
  obtain ⟨p,hp,miss⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ ha)
  have yes := h p hp
  cases neg <;> simp [move, diff] at miss yes <;> contradiction

def Ambiguous (n : Nat) : Prop :=
  ∃ s t, Shape n s ∧ Shape n t ∧ (∀ v, cov s v = cov t v) ∧
    ∀ neg u, ¬ ∀ p ∈ s, move neg u p ∈ t

def Factors (n : Nat) : Prop := ∃ r s : Nat, 3 ≤ r ∧ 3 ≤ s ∧ n = r*s

theorem noFactors : ¬ Factors 41 := by
  rintro ⟨r,s,hr,hs,e⟩
  have h : r ≤ 6 ∨ s ≤ 6 := by
    apply Decidable.byContradiction
    intro h
    have := Nat.mul_le_mul (show 7 ≤ r by omega) (show 7 ≤ s by omega)
    omega
  rcases h with h | h
  · have : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega

theorem counterexample : Ambiguous 41 ∧ ¬ Factors 41 :=
  ⟨⟨P,Q,pairShapes.1,pairShapes.2,identical,distinct⟩,noFactors⟩

theorem refutation : ¬ ∀ n : Nat, Ambiguous n ↔ Factors n :=
  fun h => noFactors ((h 41).mp counterexample.1)

#print axioms refutation
end Polyomino
