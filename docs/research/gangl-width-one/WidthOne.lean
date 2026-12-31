import Target
import Mathlib.Tactic

namespace GanglWidthOne

open scoped Classical

def Good (n : ℕ) (x : GanglArray) : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j ≤ i → i ≤ n →
    1 ≤ x i j ∧ (i < n → x (i + 1) j ≤ x i j ∧ x i j ≤ x (i + 1) (j + 1))

theorem Good.reflect {n k : ℕ} {x : GanglArray} (hx : Good n x)
    (hk : 1 ≤ k) (hkn : k < n) : Good n (ganglReflect x k) := by
  have off (i j : ℕ) (hi : i ≠ k) : ganglReflect x k i j = x i j := by
    simp [ganglReflect, hi]
  have bounds (j) (hj : 1 ≤ j) (hjk : j ≤ k) :
      let lo := if 1 < j then max (x (k + 1) j) (x (k - 1) (j - 1)) else x (k + 1) j
      let hi := if j < k then min (x (k + 1) (j + 1)) (x (k - 1) j)
        else x (k + 1) (j + 1)
      x (k + 1) j ≤ lo ∧ lo ≤ ganglReflect x k k j ∧ ganglReflect x k k j ≤ hi ∧
        hi ≤ x (k + 1) (j + 1) := by
    dsimp
    have below := (hx k j hj hjk (by omega)).2 hkn
    have hlo :
        (if 1 < j then max (x (k + 1) j) (x (k - 1) (j - 1)) else x (k + 1) j) ≤
          x k j := by
      split
      next h =>
        have upper := (hx (k - 1) (j - 1) (by omega) (by omega) (by omega)).2 (by omega)
        have e : k - 1 + 1 = k := by omega
        have e' : j - 1 + 1 = j := by omega
        rw [e, e'] at upper
        exact max_le below.1 upper.2
      next => exact below.1
    have hhi : x k j ≤
        (if j < k then min (x (k + 1) (j + 1)) (x (k - 1) j) else x (k + 1) (j + 1)) := by
      split
      next h =>
        have upper := (hx (k - 1) j hj (by omega) (by omega)).2 (by omega)
        have e : k - 1 + 1 = k := by omega
        rw [e] at upper
        exact le_min below.2 upper.1
      next => exact below.2
    simp only [ganglReflect, true_and, ite_eq_left (show 1 ≤ j ∧ j ≤ k from ⟨hj, hjk⟩)]
    refine ⟨?_, by omega, by omega, ?_⟩
    · split <;> simp
    · split <;> simp
  intro i j hj hji hin
  by_cases hik : i = k
  · subst i
    have hb := bounds j hj hji
    dsimp at hb
    have hpositive := (hx (k + 1) j hj (by omega) (by omega)).1
    refine ⟨hpositive.trans (hb.1.trans hb.2.1), fun _ => ?_⟩
    rw [off (k + 1) j (by omega), off (k + 1) (j + 1) (by omega)]
    exact ⟨hb.1.trans hb.2.1, hb.2.2.1.trans hb.2.2.2⟩
  · rw [off i j hik]
    refine ⟨(hx i j hj hji hin).1, fun hi => ?_⟩
    by_cases his : i + 1 = k
    · have h1 := (bounds j hj (by omega)).2.2.1
      have h2 := (bounds (j + 1) (by omega) (by omega)).2.1
      dsimp at h1 h2
      rw [ite_eq_left (by omega : j < k)] at h1
      rw [ite_eq_left (by omega : 1 < j + 1)] at h2
      have hk' : k - 1 = i := by omega
      rw [hk'] at h1 h2
      rw [his]
      exact ⟨h1.trans (min_le_right _ _), (le_max_right _ _).trans h2⟩
    · rw [off (i + 1) j his, off (i + 1) (j + 1) his]
      exact (hx i j hj hji hin).2 hi

theorem sweep_shift {c : ℕ → ℕ} (x : GanglArray) (s t : ℕ)
    (hx : ∀ i j, 1 ≤ j → j ≤ i → i ≤ t + 1 → x i j = c (j + s)) :
    ∀ i j, 1 ≤ j → j ≤ i → i ≤ t →
      (List.range t).foldl (fun z k => ganglReflect z (k + 1)) x i j = c (j + (s + 1)) := by
  have auxiliary (q : ℕ) (hqt : q ≤ t) : ∀ i j, 1 ≤ j → j ≤ i → i ≤ t + 1 →
      (List.range q).foldl (fun z k => ganglReflect z (k + 1)) x i j =
        c (j + s + if i ≤ q then 1 else 0) := by
    induction q with
    | zero =>
      intro i j hj hji hit
      simpa [show ¬ i ≤ 0 by omega] using hx i j hj hji hit
    | succ q ih =>
      intro i j hj hji hit
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hiq : i = q + 1
      · subst i
        simp only [ganglReflect, true_and, ite_eq_left (show 1 ≤ j ∧ j ≤ q + 1 from ⟨hj,hji⟩),
          ite_eq_left (show q + 1 ≤ q + 1 from le_rfl)]
        have oldLower : (List.range q).foldl (fun z k => ganglReflect z (k + 1)) x (q + 1 + 1) j =
            c (j + s) := by
          simpa [show ¬ q + 1 + 1 ≤ q by omega] using
            ih (by omega) (q + 1 + 1) j hj (by omega) (by omega)
        have oldUpper : (List.range q).foldl (fun z k => ganglReflect z (k + 1)) x (q + 1 + 1)
            (j + 1) = c (j + s + 1) := by
          simpa [show ¬ q + 1 + 1 ≤ q by omega, Nat.add_right_comm] using
            ih (by omega) (q + 1 + 1) (j + 1) (by omega) (by omega) (by omega)
        have oldMiddle : (List.range q).foldl (fun z k => ganglReflect z (k + 1)) x (q + 1) j =
            c (j + s) := by
          simpa [show ¬ q + 1 ≤ q by omega] using ih (by omega) (q + 1) j hj hji hit
        rw [oldLower, oldUpper, oldMiddle]
        have hlo :
            (if 1 < j then max (c (j + s))
              ((List.range q).foldl (fun z k => ganglReflect z (k + 1)) x (q + 1 - 1) (j - 1))
              else c (j + s)) = c (j + s) := by
          split
          next h =>
            rw [ih (by omega) _ _ (by omega) (by omega) (by omega)]
            simp only [Nat.add_sub_cancel, ite_eq_left (le_refl q)]
            rw [show j - 1 + s + 1 = j + s by omega, max_self]
          next => rfl
        have hhi :
            (if j < q + 1 then min (c (j + s + 1))
              ((List.range q).foldl (fun z k => ganglReflect z (k + 1)) x (q + 1 - 1) j)
              else c (j + s + 1)) = c (j + s + 1) := by
          split
          next h =>
            rw [ih (by omega) _ _ hj (by omega) (by omega)]
            simp
          next => rfl
        rw [hlo, hhi, Nat.add_sub_cancel_left]
      · rw [ganglReflect, ite_eq_right (fun h => hiq h.1), ih (by omega) _ _ hj hji hit]
        by_cases hi : i ≤ q
        · simp [hi, show i ≤ q + 1 by omega]
        · simp [hi, show ¬ i ≤ q + 1 by omega]
  intro i j hj hji hit
  simpa [hit, Nat.add_assoc] using auxiliary t le_rfl i j hj hji (by omega)

def sweeps (t : ℕ) (x : GanglArray) : GanglArray :=
  (List.range t).reverse.foldl
    (fun y q => (List.range (q + 1)).foldl (fun z k => ganglReflect z (k + 1)) y) x

lemma sweeps_succ (t : ℕ) (x : GanglArray) :
    sweeps (t + 1) x =
      sweeps t ((List.range (t + 1)).foldl (fun z k => ganglReflect z (k + 1)) x) := by
  simp [sweeps, List.range_succ]

theorem sweep_keeps {i j : ℕ} (x : GanglArray) (t : ℕ) (ht : t < i) :
    (List.range t).foldl (fun z k => ganglReflect z (k + 1)) x i j = x i j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append]
    simp [ganglReflect, show i ≠ t + 1 by omega, ih (by omega)]

theorem sweeps_keep {i j : ℕ} (x : GanglArray) (t : ℕ) (ht : t < i) :
    sweeps t x i j = x i j := by
  induction t generalizing x with
  | zero => simp [sweeps]
  | succ t ih =>
    rw [sweeps_succ, ih _ (by omega)]
    exact sweep_keeps x (t + 1) ht

theorem sweeps_shift {c : ℕ → ℕ} (t s : ℕ) (x : GanglArray)
    (hx : ∀ i j, 1 ≤ j → j ≤ i → i ≤ t + 1 → x i j = c (j + s)) :
    ∀ i j, 1 ≤ j → j ≤ i → i ≤ t + 1 → sweeps t x i j = c (j + (s + (t + 1 - i))) := by
  induction t generalizing x s with
  | zero =>
    intro i j hj hji hit
    simpa [sweeps, show i = 1 by omega] using hx i j hj hji hit
  | succ t ih =>
    intro i j hj hji hit
    rw [sweeps_succ]
    by_cases hle : i ≤ t + 1
    · rw [ih (s + 1) _ (sweep_shift x s (t + 1) hx) i j hj hji hle]
      congr 1
      omega
    · rw [sweeps_keep _ t (by omega), sweep_keeps x (t + 1) (by omega), hx i j hj hji hit]
      congr 1
      omega

theorem column_constant_evacuation {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ)
    {x : GanglArray} (hx : ∀ i j, 1 ≤ j → j ≤ i → i ≤ n → x i j = c j)
    {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hin : i ≤ n) :
    ganglEvacuate n x i j = c (j + (n - i)) := by
  have h : n - 1 + 1 = n := by omega
  simpa [ganglEvacuate, sweeps, h] using
    sweeps_shift (n - 1) 0 x (fun i j a b d => by simpa using hx i j a b (by omega))
      i j hj hji (by omega)

theorem sweep_good {n : ℕ} (x : GanglArray) (hx : Good n x) (t : ℕ) (ht : t < n) :
    Good n ((List.range t).foldl (fun z k => ganglReflect z (k + 1)) x) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [List.range_succ, List.foldl_append]
    simpa only [List.foldl_cons, List.foldl_nil] using
      (ih (by omega)).reflect (k := t + 1) (by omega) ht

theorem sweeps_good {n : ℕ} (x : GanglArray) (hx : Good n x) (t : ℕ) (ht : t < n) :
    Good n (sweeps t x) := by
  induction t generalizing x with
  | zero => simpa [sweeps] using hx
  | succ t ih =>
    rw [sweeps_succ]
    exact ih _ (sweep_good x hx (t + 1) ht) (by omega)

theorem Good.downRight {n : ℕ} {x : GanglArray} (hx : Good n x) (i j d : ℕ)
    (hj : 1 ≤ j) (hji : j ≤ i) (hin : i + d ≤ n) : x i j ≤ x (i + d) (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans
      ((hx (i + d) (j + d) (by omega) (by omega) (by omega)).2 (by omega)).2

theorem diagonal_step {n : ℕ} {x : GanglArray} (hx : Good n x) {i : ℕ}
    (hi : 1 ≤ i) (hin : i < n) : x i i ≤ x (i + 1) (i + 1) :=
  ((hx i i hi le_rfl (by omega)).2 hin).2

theorem entry_good {n : ℕ} {a : GanglGrid n} (ha : ganglMagog a) : Good n (ganglEntry a) :=
  fun i j hj hji hin => ⟨(ha i j hj hji hin).1, (ha i j hj hji hin).2.2⟩

theorem magogMask_one {n i j : ℕ} (hn : 3 ≤ n) :
    (1 ≤ j ∧ j ≤ i ∧ i ≤ n ∧ i + 1 ≤ j + 1 ∧ n + i + 1 ≤ 2 * j + (n - 2)) ↔
      (i = j ∧ 3 ≤ i ∧ i ≤ n) := by omega

theorem gogAmMask_one {n i j : ℕ} :
    (1 ≤ j ∧ j ≤ i ∧ i ≤ n ∧ j ≤ 1 ∧ i + 1 + 1 < n + j) ↔
      (j = 1 ∧ 1 ≤ i ∧ i + 2 ≤ n) := by omega

def reverseCut (n : ℕ) (x : GanglArray) : GanglArray :=
  fun i j => if j = 1 ∧ 1 ≤ i ∧ i + 2 ≤ n then x (n + 1 - i) (n + 1 - i) else 0

def columnGrid (n : ℕ) (c : ℕ → ℕ) (hc : ∀ j ≤ n, c j ≤ n) : GanglGrid n :=
  fun _ j => ⟨c j.val, by have := hc j.val (by omega); omega⟩

lemma columnGrid_entry {n : ℕ} {c : ℕ → ℕ} {hc : ∀ j ≤ n, c j ≤ n} {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : ganglEntry (columnGrid n c hc) i j = c j := by
  simp [ganglEntry, columnGrid, show i < n + 1 by omega, show j < n + 1 by omega]

theorem columnGrid_magog {n : ℕ} {c : ℕ → ℕ} {hc : ∀ j ≤ n, c j ≤ n}
    (hbound : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ c j ∧ c j ≤ j)
    (hstep : ∀ j, 1 ≤ j → j < n → c j ≤ c (j + 1)) :
    ganglMagog (columnGrid n c hc) := by
  intro i j hj hji hin
  rw [columnGrid_entry hin (by omega)]
  exact ⟨(hbound j hj (by omega)).1, (hbound j hj (by omega)).2, fun hi => by
    rw [columnGrid_entry (by omega) (by omega), columnGrid_entry (by omega) (by omega)]
    exact ⟨le_rfl, hstep j hj (by omega)⟩⟩

/-- The two frozen projected families are related by reversal at width one. -/
theorem image_one (n : ℕ) (hn : 3 ≤ n) :
    let full := Finset.univ.filter (ganglMagog (n := n))
    (full.image (fun a => ganglGOGAmCut n 1 1 (ganglEvacuate n (ganglEntry a)))) =
      (full.image (fun a => ganglMagogCut n 1 (n - 2) (ganglEntry a))).image (reverseCut n) := by
  classical
  simp only [Finset.ext_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y
  constructor
  · rintro ⟨a, ha, rfl⟩
    let z := ganglEvacuate n (ganglEntry a)
    have hz : Good n z := sweeps_good _ (entry_good ha) (n - 1) (by omega)
    have hbottom (j : ℕ) : z n j = ganglEntry a n j := sweeps_keep _ (n - 1) (by omega)
    let c : ℕ → ℕ := fun j => if 3 ≤ j ∧ j ≤ n then z (n + 1 - j) 1 else 1
    have hb (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : 1 ≤ c j ∧ c j ≤ j := by
      by_cases hj3 : 3 ≤ j
      · have hs : c j = z (n + 1 - j) 1 := by simp [c, hj3, hjn]
        have hle := hz.downRight (n + 1 - j) 1 (j - 1) (by omega) (by omega) (by omega)
        rw [show n + 1 - j + (j - 1) = n by omega, show 1 + (j - 1) = j by omega,
          hbottom] at hle
        exact ⟨hs ▸ (hz (n + 1 - j) 1 (by omega) (by omega) (by omega)).1,
          hs ▸ hle.trans (ha n j hj hjn le_rfl).2.1⟩
      · simp [c, hj3, hj]
    have hstep (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : c j ≤ c (j + 1) := by
      by_cases hj3 : 3 ≤ j
      · simp only [c, ite_eq_left (show 3 ≤ j ∧ j ≤ n from by omega),
          ite_eq_left (show 3 ≤ j + 1 ∧ j + 1 ≤ n from by omega)]
        have h := ((hz (n + 1 - (j + 1)) 1 (by omega) (by omega) (by omega)).2 (by omega)).1
        rwa [show n + 1 - (j + 1) + 1 = n + 1 - j by omega] at h
      · rw [show c j = 1 by simp [c, hj3]]
        exact (hb (j + 1) (by omega) (by omega)).1
    have hc (j : ℕ) (hjn : j ≤ n) : c j ≤ n := by
      by_cases hj : 1 ≤ j
      · exact (hb j hj hjn).2.trans hjn
      · simp [c, show ¬ 3 ≤ j by omega, show 1 ≤ n by omega]
    refine ⟨_, ⟨columnGrid n c hc, columnGrid_magog hb hstep, rfl⟩, ?_⟩
    funext i j
    simp only [reverseCut, ganglGOGAmCut, gogAmMask_one]
    by_cases h : j = 1 ∧ 1 ≤ i ∧ i + 2 ≤ n
    · have hi : 3 ≤ n + 1 - i ∧ n + 1 - i ≤ n := by omega
      rw [ite_eq_left h, ite_eq_left h]
      unfold ganglMagogCut
      simp only [magogMask_one hn, true_and, ite_eq_left hi, columnGrid_entry hi.2 hi.2]
      simp [c, hi, h.1, z, show n + 1 - (n + 1 - i) = i by omega]
    · simp [h]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    let c : ℕ → ℕ := fun j => ganglEntry a j j
    have hb (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : 1 ≤ c j ∧ c j ≤ j :=
      ⟨(ha j j hj le_rfl hjn).1, (ha j j hj le_rfl hjn).2.1⟩
    have hstep (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : c j ≤ c (j + 1) :=
      diagonal_step (entry_good ha) hj hjn
    have hc (j : ℕ) (hjn : j ≤ n) : c j ≤ n := by
      have hj : j < n + 1 := by omega
      have hfin := (a ⟨j, hj⟩ ⟨j, hj⟩).isLt
      simp only [c, ganglEntry, dite_eq_left hj]
      omega
    refine ⟨columnGrid n c hc, columnGrid_magog hb hstep, ?_⟩
    funext i j
    simp only [reverseCut, ganglGOGAmCut, gogAmMask_one]
    by_cases h : j = 1 ∧ 1 ≤ i ∧ i + 2 ≤ n
    · have hi : 3 ≤ n + 1 - i ∧ n + 1 - i ≤ n := by omega
      rw [ite_eq_left h, ite_eq_left h]
      unfold ganglMagogCut
      simp only [magogMask_one hn, true_and, ite_eq_left hi, h.1]
      rw [column_constant_evacuation (by omega) c
        (fun i j _ hj hi => columnGrid_entry hi (hj.trans hi)) (by omega) (by omega) (by omega)]
      rw [show 1 + (n - i) = n + 1 - i by omega]
    · simp [h]

theorem reverseCut_injOn (n : ℕ) (hn : 3 ≤ n) :
    Set.InjOn (reverseCut n) ↑((Finset.univ.filter (ganglMagog (n := n))).image
      (fun a => ganglMagogCut n 1 (n - 2) (ganglEntry a))) := by
  classical
  rintro _ ha _ hb he
  rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩
  funext i j
  by_cases h : i = j ∧ 3 ≤ i ∧ i ≤ n
  · have h' : 1 ≤ n + 1 - i ∧ n + 1 - i + 2 ≤ n := by omega
    have hv := congrFun (congrFun he (n + 1 - i)) 1
    simp only [reverseCut, true_and, ite_eq_left h', show n + 1 - (n + 1 - i) = i by omega] at hv
    simpa only [h.1] using hv
  · simp only [ganglMagogCut, magogMask_one hn, ite_eq_right h]

/-- The exact frozen cardinality assertion restricted to width one. -/
theorem target_width_one (n l r : ℕ) (hl : 1 ≤ l) (hn : l + 2 ≤ n)
    (hr : n + l < r + 3) (hk : r + 2 - n = 1) :
    let k := r + 2 - n
    let full := Finset.univ.filter (ganglMagog (n := n))
    (full.image (fun a => ganglMagogCut n k (r - l) (ganglEntry a))).card =
      (full.image (fun a => ganglGOGAmCut n k l (ganglEvacuate n (ganglEntry a)))).card := by
  classical
  have hnl : 3 ≤ n := by omega
  have h : l = 1 := by omega
  have hr' : r - l = n - 2 := by omega
  dsimp
  rw [hk, hr', h, image_one n hnl, Finset.card_image_of_injOn (reverseCut_injOn n hnl)]

end GanglWidthOne

#print axioms GanglWidthOne.target_width_one
