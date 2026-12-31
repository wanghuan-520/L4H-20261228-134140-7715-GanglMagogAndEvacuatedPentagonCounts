import Target
import Mathlib.Tactic

namespace GanglWidthTwo

abbrev Column := ℕ → ℕ

/-- One step of the Biane–Cheballah forward algorithm, with plateau end `h`. -/
def forwardA (a : Column) (i h : ℕ) : Column :=
  fun t => if i < t ∧ t < h then a (t + 1) else a t

def forwardB (b : Column) (i h : ℕ) : Column :=
  fun t => if i < t ∧ t ≤ h then b t - 1 else b t

/-- The corrected local inverse uses the plateau start and the moved inversion. -/
def backwardA (a : Column) (p j : ℕ) : Column :=
  fun t => if p ≤ t ∧ t ≤ j then a (t - 1) else a t

def backwardB (b : Column) (p j : ℕ) : Column :=
  fun t => if p ≤ t ∧ t ≤ j + 1 then b t + 1 else b t

theorem moved_inversion {a : Column} {i h : ℕ}
    (hih : i < h) (hinv : a i = a (i + 1)) :
    forwardA a i h (h - 1) = forwardA a i h h := by
  by_cases hh : h = i + 1
  · simpa [forwardA, hh] using hinv
  · have h1 : i < h - 1 ∧ h - 1 < h := by omega
    have h2 : ¬ (i < h ∧ h < h) := by omega
    simp only [forwardA, ite_eq_left h1, ite_eq_right h2, show h - 1 + 1 = h by omega]

theorem plateau_start {b : Column} {i h : ℕ}
    (hih : i < h) (hb : b h = b (i + 1))
    (hpos : 1 ≤ b h) (hmono : ∀ t ≤ i, b (i + 1) ≤ b t) :
    forwardB b i h (i + 1) = forwardB b i h h ∧
      ∀ t < i + 1, forwardB b i h t ≠ forwardB b i h h := by
  have hs : i < i + 1 ∧ i + 1 ≤ h := by omega
  simp only [forwardB, ite_eq_left hs, ite_eq_left (show i < h ∧ h ≤ h from ⟨hih, le_rfl⟩)]
  refine ⟨by rw [hb], ?_⟩
  intro t ht
  rw [ite_eq_right (show ¬ (i < t ∧ t ≤ h) by omega)]
  have hbt := hmono t (by omega)
  omega

theorem corrected_inverseA {a : Column} {i h : ℕ}
    (hih : i < h) (hinv : a i = a (i + 1)) :
    backwardA (forwardA a i h) (i + 1) (h - 1) = a := by
  funext t
  by_cases ht : i + 1 ≤ t ∧ t ≤ h - 1
  · rw [backwardA, ite_eq_left ht]
    by_cases hti : t = i + 1
    · subst t
      simpa [forwardA] using hinv
    · rw [forwardA, ite_eq_left (show i < t - 1 ∧ t - 1 < h by omega)]
      rw [show t - 1 + 1 = t by omega]
  · rw [backwardA, ite_eq_right ht, forwardA, ite_eq_right (by omega : ¬ (i < t ∧ t < h))]

theorem corrected_inverseB {b : Column} {i h : ℕ}
    (hih : i < h) (hpos : ∀ t, i < t → t ≤ h → 1 ≤ b t) :
    backwardB (forwardB b i h) (i + 1) (h - 1) = b := by
  funext t
  by_cases ht : i < t ∧ t ≤ h
  · have hp := hpos t ht.1 ht.2
    rw [backwardB, ite_eq_left (show i + 1 ≤ t ∧ t ≤ h - 1 + 1 by omega)]
    rw [forwardB, ite_eq_left ht]
    omega
  · rw [backwardB, ite_eq_right (show ¬ (i + 1 ≤ t ∧ t ≤ h - 1 + 1) by omega)]
    rw [forwardB, ite_eq_right ht]

/-- Both columns round-trip for an arbitrary admissible forward step.
The inverse takes the first occurrence of the new plateau value and the moved inversion. -/
theorem one_step_round_trip {a b : Column} {i h : ℕ}
    (hih : i < h) (hinv : a i = a (i + 1))
    (hplateau : ∀ t, i < t → t ≤ h → b t = b (i + 1))
    (hpos : 1 ≤ b (i + 1)) (hmono : ∀ t ≤ i, b (i + 1) ≤ b t) :
    let a' := forwardA a i h
    let b' := forwardB b i h
    a' (h - 1) = a' h ∧
    (b' (i + 1) = b' h ∧ ∀ t < i + 1, b' t ≠ b' h) ∧
    backwardA a' (i + 1) (h - 1) = a ∧
    backwardB b' (i + 1) (h - 1) = b := by
  refine ⟨moved_inversion hih hinv, ?_, corrected_inverseA hih hinv,
    corrected_inverseB hih (fun t ht hth => (hplateau t ht hth).symm ▸ hpos)⟩
  exact plateau_start hih (hplateau h hih le_rfl) (by rwa [hplateau h hih le_rfl]) hmono


/-- The endpoint selectors follow the published descending and ascending scans. -/
def lastEqual (n : ℕ) (b : Column) (i : ℕ) : ℕ :=
  (((List.range' (i + 1) (n - i)).reverse).find? fun j =>
    b j == b (i + 1)).getD (i + 1)

def firstEqual (b : Column) (j : ℕ) : ℕ :=
  ((List.range' 2 j).find? fun t => b t == b (j + 1)).getD (j + 1)

theorem lastEqual_eq {b : Column} {n i h : ℕ}
    (hih : i < h) (hhn : h ≤ n) (heq : b h = b (i + 1))
    (hmax : ∀ t, h < t → t ≤ n → b t ≠ b (i + 1)) :
    lastEqual n b i = h := by
  have hsplit : List.range' (i + 1) (n - i) =
      List.range' (i + 1) (h - (i + 1)) ++ [h] ++ List.range' (h + 1) (n - h) := by
    have hfirst : List.range' (i + 1) (h - (i + 1)) ++ [h] =
        List.range' (i + 1) (h - i) := by
      rw [show h - i = (h - (i + 1)) + 1 by omega, List.range'_concat]
      simp [show i + 1 + (h - (i + 1)) = h by omega]
    rw [hfirst, show h + 1 = (i + 1) + (h - i) by omega, List.range'_append_1]
    rw [show h - i + (n - h) = n - i by omega]
  have hf : ((List.range' (i + 1) (n - i)).reverse.find? fun j =>
      b j == b (i + 1)) = some h := by
    apply List.find?_eq_some_iff_append.mpr
    refine ⟨by simp [heq], (List.range' (h + 1) (n - h)).reverse,
      (List.range' (i + 1) (h - (i + 1))).reverse, ?_, ?_⟩
    · simp [hsplit]
    · intro t ht
      simp only [List.mem_reverse, List.mem_range'_1] at ht
      simpa using hmax t (by omega) (by omega)
  simp [lastEqual, hf]

theorem firstEqual_eq {b : Column} {p j : ℕ}
    (hp : 2 ≤ p) (hpj : p ≤ j + 1) (heq : b p = b (j + 1))
    (hmin : ∀ t, 2 ≤ t → t < p → b t ≠ b (j + 1)) :
    firstEqual b j = p := by
  have hsplit : List.range' 2 j = List.range' 2 (p - 2) ++ p :: List.range' (p + 1) (j + 1 - p) := by
    rw [← List.range'_succ]
    calc
      _ = List.range' 2 ((p - 2) + (j + 1 - p + 1)) := by congr 1; omega
      _ = _ := by
        rw [← List.range'_append_1, show 2 + (p - 2) = p by omega]
  have hf : ((List.range' 2 j).find? fun t => b t == b (j + 1)) = some p := by
    apply List.find?_eq_some_iff_append.mpr
    refine ⟨by simp [heq], _, _, hsplit, ?_⟩
    intro t ht
    simp only [List.mem_range'_1] at ht
    simpa using hmin t (by omega) (by omega)
  simp [firstEqual, hf]

theorem scan_round_trip {a b : Column} {n i h : ℕ}
    (hi : 1 ≤ i) (hih : i < h) (hhn : h ≤ n) (hinv : a i = a (i + 1))
    (hplateau : ∀ t, i < t → t ≤ h → b t = b (i + 1))
    (hpos : 1 ≤ b (i + 1)) (hmono : ∀ t ≤ i, b (i + 1) ≤ b t)
    (hmax : ∀ t, h < t → t ≤ n → b t ≠ b (i + 1)) :
    let a' := forwardA a i (lastEqual n b i)
    let b' := forwardB b i (lastEqual n b i)
    let j := h - 1
    a' j = a' (j + 1) ∧
      backwardA a' (firstEqual b' j) j = a ∧
      backwardB b' (firstEqual b' j) j = b := by
  dsimp
  rw [lastEqual_eq hih hhn (hplateau h hih le_rfl) hmax]
  have hstep := one_step_round_trip hih hinv hplateau hpos hmono
  dsimp at hstep
  have hh : h - 1 + 1 = h := by omega
  have hfirst : firstEqual (forwardB b i h) (h - 1) = i + 1 := by
    apply firstEqual_eq (by omega) (by omega)
    · simpa only [hh] using hstep.2.1.1
    · intro t _ ht
      simpa only [hh] using hstep.2.1.2 t ht
  rw [hfirst, hh]
  exact ⟨hstep.1, hstep.2.2⟩


/-- A descending-processed step leaves all earlier first-column inversions untouched. -/
theorem earlier_inversions_unchanged {a : Column} {t i h : ℕ} (ht : t < i) :
    forwardA a i h t = forwardA a i h (t + 1) ↔ a t = a (t + 1) := by
  simp only [forwardA, ite_eq_right (show ¬ (i < t ∧ t < h) by omega),
    ite_eq_right (show ¬ (i < t + 1 ∧ t + 1 < h) by omega)]

/-- Shortening a maximal constant block preserves the order in the second column. -/
theorem forwardB_antitone {b : Column} {n i h : ℕ}
    (hb : ∀ u v, 2 ≤ u → u ≤ v → v ≤ n → b v ≤ b u)
    (hmax : ∀ v, h < v → v ≤ n → b v ≠ b h) :
    ∀ u v, 2 ≤ u → u ≤ v → v ≤ n →
      forwardB b i h v ≤ forwardB b i h u := by
  intro u v hu huv hv
  have hle := hb u v hu huv hv
  by_cases hlu : i < u ∧ u ≤ h
  · by_cases hlv : i < v ∧ v ≤ h
    · simp only [forwardB, ite_eq_left hlu, ite_eq_left hlv]
      omega
    · have hhv : h < v := by omega
      have hbh := hb h v (by omega) (by omega) hv
      have hbu := hb u h hu hlu.2 (by omega)
      have hne := hmax v hhv hv
      simp only [forwardB, ite_eq_left hlu, ite_eq_right hlv]
      omega
  · by_cases hlv : i < v ∧ v ≤ h
    · simp only [forwardB, ite_eq_right hlu, ite_eq_left hlv]
      omega
    · simpa only [forwardB, ite_eq_right hlu, ite_eq_right hlv] using hle

end GanglWidthTwo

#print axioms GanglWidthTwo.one_step_round_trip

#print axioms GanglWidthTwo.scan_round_trip

#print axioms GanglWidthTwo.forwardB_antitone
