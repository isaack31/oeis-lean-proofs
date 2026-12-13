import Conjectures.RankKernel
import Conjectures.Barrier

/-! The two last ranks cross at order nine. To check order eight, the
prefix barrier leaves only 5! possible rows. -/
namespace HT.Stable

def five (a b c d e : ℕ) : Seq
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | j => j+1

/-- Suffix, in reverse order. The index i is rank minus one. -/
def ends (n i : ℕ) : Seq :=
  match i with
  | 0 => five 1 2 3 4 5
  | 1 => five 2 1 3 4 5
  | 2 => five 1 3 2 4 5
  | 3 => five 3 1 2 4 5
  | 4 => five 1 2 4 3 5
  | 5 => five 2 3 1 4 5
  | 6 => five 2 1 4 3 5
  | 7 => five 3 2 1 4 5
  | 8 => if n = 8 then five 1 2 3 5 4 else five 1 4 2 3 5
  | _ => if n = 8 then five 1 4 2 3 5 else five 1 2 3 5 4

private abbrev noRepeat (f : Seq) : Prop := ∀ i j : Fin 5, f i = f j → i = j

theorem endsShape (n : ℕ) (i : Fin 10) : Shape 5 (ends n i) := by
  have check : ∀ i : Fin 10, (∀ j : Fin 5, 1 ≤ ends n i j ∧ ends n i j ≤ 5) ∧
      noRepeat (ends n i) := by
    by_cases h : n = 8
    · subst n
      decide +kernel
    · have eq : ends n = ends 9 := by
        funext t
        unfold ends
        split <;> simp [h]
      rw [eq]
      decide +kernel
  exact ⟨fun j hj => (check i).1 ⟨j,hj⟩,
    fun j hj k hk e => congrArg Fin.val ((check i).2 ⟨j,hj⟩ ⟨k,hk⟩ e)⟩

private def score8 (f : Seq) := perm (W 9 (put 8 5 f)) 8

private abbrev passes (f : Seq) : Prop :=
  score8 f < score8 (ends 8 9) ∨ ∃ i : Fin 10, ∀ j : Fin 5, f j = ends 8 i j

/-- Prune a repeated digit before introducing the next digit. Only the
5·4·3·2·1 valid suffixes reach the permanent calculation. -/
private theorem small8 : ∀ a b : Fin 5, a ≠ b →
    ∀ c : Fin 5, a ≠ c ∧ b ≠ c →
    ∀ d : Fin 5, a ≠ d ∧ b ≠ d ∧ c ≠ d →
    ∀ e : Fin 5, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e →
    passes (five (a.val+1) (b.val+1) (c.val+1) (d.val+1) (e.val+1)) := by
  decide +kernel

private theorem order8 : StrictAnti (fun i : Fin 10 => (entry 8 5 (ends 8 i)).permanent) := by
  have t : ∀ i j : Fin 10, i < j → score8 (ends 8 j) < score8 (ends 8 i) := by
    decide +kernel
  intro i j ij
  simp only [entry, formula]
  exact t i j ij

private theorem suffix8 {a : Seq} (v : Valid 8 9 a) (pre : ∀ i < 3, a i = best 8 i)
    (close : score8 (ends 8 9) ≤ perm (W 9 a) 8) :
    ∃ i : Fin 10, ht 8 9 a = entry 8 5 (ends 8 i) := by
  let f : Seq := fun j => a (7-j)
  have ok : Shape 5 f := suffixShape (by decide : 5 ≤ 8) v pre
  obtain ⟨g, hg⟩ := asWord ok
  have digit (j : Fin 5) : f j = (g j).val + 1 := by
    simpa only [word, dif_pos j.isLt] using hg j j.isLt
  let x := five ((g 0).val+1) ((g 1).val+1) ((g 2).val+1) ((g 3).val+1) ((g 4).val+1)
  have eq (j : ℕ) (hj : j < 5) : f j = x j := by
    have := digit ⟨j,hj⟩
    interval_cases j <;> exact this
  have cert : passes x := by
    refine small8 (g 0) (g 1) ?_ (g 2) ?_ (g 3) ?_ (g 4) ?_
    all_goals repeat' apply And.intro
    all_goals exact g.injective.ne (by decide)
  rcases cert with lt | ⟨i, row⟩
  · have same : ht 8 9 a = entry 8 5 x := entryCongr pre eq
    unfold entry at same
    have e := congrArg Matrix.permanent same
    rw [formula, formula] at e
    exact False.elim (lt.not_ge (close.trans e.le))
  · exact ⟨i, entryCongr pre (fun j hj => (eq j hj).trans (row ⟨j,hj⟩))⟩

theorem ranksTenOfCut {n : ℕ} (f : Fin 10 → Mat n)
    (ok : ∀ i, Admissible (f i)) (ord : StrictAnti (fun i => (f i).permanent))
    (cover : ∀ M, Admissible M → (f 9).permanent ≤ M.permanent → ∃ i, M = f i) :
    Ranks f := by
  refine ⟨ok, ord, fun M v => ?_⟩
  rcases lt_or_ge M.permanent (f 9).permanent with low | close
  · exact Or.inr fun i => low.trans_le (ord.antitone (show i ≤ (9 : Fin 10) by omega))
  · exact Or.inl (cover M v close)

theorem tenEight : Ranks (fun i : Fin 10 => entry 8 5 (ends 8 i)) := by
  refine ranksTenOfCut _ (fun i => admissibleEntry (by decide) (endsShape 8 i)) order8 ?_
  rintro M ⟨b, a, p, rfl⟩ close
  have v := valid_iff_perm.mpr p
  simp only [entry, formula, show (9 : Fin 10).val = 9 by rfl] at close
  change score8 (ends 8 9) ≤ perm (W b a) 8 at close
  have hb : b = 9 := by
    by_contra ne
    have := v.sub
    have t : perm (B 8) 8 < score8 (ends 8 9) := by decide +kernel
    exact t.not_ge (close.trans (lowerCase v (by omega)))
  subst b
  have t : perm (W 9 (adjacent 8 3)) 8 < score8 (ends 8 9) := by decide +kernel
  rcases prefixBarrier (by decide) (by decide : 2 ≤ 3) (by decide) v (t.le.trans close)
      with pre | same
  · exact suffix8 v pre close
  · have eq := congrArg Matrix.permanent (ht_congr (b := 9) same)
    rw [formula, formula] at eq
    exact False.elim (t.not_ge (close.trans eq.le))

#print axioms tenEight
end HT.Stable
