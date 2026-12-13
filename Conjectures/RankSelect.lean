import Conjectures.RankKernel
import Mathlib.Data.Finset.Sort

namespace HT.Stable
open Finset

/-- Order a finite set of losses. A known subfamily of sufficient size
lies below an exclusion threshold, so the first r entries are safe. -/
theorem selectRanks {α β : Type} [Fintype α] [Fintype β] {r : ℕ}
    (size : r ≤ Fintype.card β) (loss : α → ℤ) (distinct : Function.Injective loss)
    (embed : β → α) (inj : Function.Injective embed) (safe : α → Prop)
    (ins : ∀ b, safe (embed b)) (closed : ∀ a b, loss a ≤ loss b → safe b → safe a) :
    ∃ f : Fin r → α, StrictMono (fun i => loss (f i)) ∧ (∀ i, safe (f i)) ∧
      ∀ a, (∃ i, a = f i) ∨ ∀ i, loss (f i) < loss a := by
  classical
  let s := (univ.filter safe).image loss
  have card : r ≤ s.card := by
    have sub : univ.image (loss ∘ embed) ⊆ s := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨embed b, mem_filter.mpr ⟨mem_univ _, ins b⟩, rfl⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ (distinct.comp inj), card_univ] at h
    exact size.trans h
  let e := s.orderIsoOfFin rfl
  have lift (i : Fin r) : ∃ a, safe a ∧ loss a = (e (i.castLE card)).val := by
    obtain ⟨a, ha, h⟩ := mem_image.mp (e (i.castLE card)).property
    exact ⟨a, (mem_filter.mp ha).2, h⟩
  choose f hf he using lift
  refine ⟨f, ?_, hf, ?_⟩
  · intro i j h
    change loss (f i) < loss (f j)
    rw [he, he]
    exact e.strictMono (Fin.strictMono_castLE card h)
  intro a
  by_cases ha : safe a
  · let x : ↥s := ⟨loss a, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩⟩
    obtain ⟨j, hj⟩ := e.surjective x
    by_cases h : j.val < r
    · refine Or.inl ⟨⟨j.val, h⟩, distinct ?_⟩
      rw [he]
      exact congrArg Subtype.val hj.symm
    · refine Or.inr fun i => ?_
      rw [he]
      change _ < x.val
      rw [← hj]
      exact e.strictMono (show (i.castLE card).val < j.val from i.isLt.trans_le (le_of_not_gt h))
  · exact Or.inr fun i => lt_of_not_ge fun h => ha (closed a _ h (hf i))

theorem word_injective {k : ℕ} {a b : Equiv.Perm (Fin k)}
    (eq : ∀ i < k, word a i = word b i) : a = b := by
  ext i
  have e := eq i i.isLt
  simp only [word, dif_pos i.isLt] at e
  exact Nat.succ.inj e

/-- Extend a shorter permutation without moving any of the larger symbols. -/
theorem extendWord {m L : ℕ} (ml : m ≤ L) :
    ∃ g : Equiv.Perm (Fin m) → Equiv.Perm (Fin L),
      Function.Injective g ∧ ∀ σ, word (g σ) = word σ := by
  have lift (σ : Equiv.Perm (Fin m)) : ∃ τ : Equiv.Perm (Fin L), word τ = word σ := by
    have sh : Shape L (word σ) := by
      have h := wordShape σ
      constructor
      · intro i hi
        by_cases im : i < m
        · have := h.1 i im
          omega
        · simp only [word, dif_neg im]
          omega
      · intro i hi j hj
        by_cases im : i < m
        · by_cases jm : j < m
          · exact h.2 _ im _ jm
          · have := h.1 i im
            rw [show word σ j = j+1 by simp [word, jm]]
            omega
        · rw [show word σ i = i+1 by simp [word, im]]
          by_cases jm : j < m
          · have := h.1 j jm
            omega
          · simp [word, jm]
    obtain ⟨τ, h⟩ := asWord sh
    refine ⟨τ, funext fun i => ?_⟩
    by_cases hi : i < L
    · exact (h i hi).symm
    · simp [word, hi, show ¬ i < m by omega]
  choose g h using lift
  refine ⟨g, ?_, h⟩
  intro a b eq
  apply word_injective
  rw [← h a, ← h b, eq]
  simp

end HT.Stable
