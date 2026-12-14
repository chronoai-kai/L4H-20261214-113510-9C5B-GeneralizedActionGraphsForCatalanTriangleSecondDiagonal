import Target
import Mathlib

theorem catalan_choose_sub (m : ℕ) :
    catalan (m + 1) = (2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m := by
  have hc := succ_mul_catalan_eq_centralBinom (m + 1)
  change (m + 1 + 1) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) at hc
  have hr := Nat.choose_succ_right_eq (2 * (m + 1)) m
  rw [show 2 * (m + 1) - m = m + 2 by omega] at hr
  have he :
      ((2 * (m + 1)).choose m + catalan (m + 1)) * (m + 2) =
        (2 * (m + 1)).choose (m + 1) * (m + 2) := by
    calc
      _ = (2 * (m + 1)).choose m * (m + 2) + (2 * (m + 1)).choose (m + 1) := by
        rw [Nat.add_mul, Nat.mul_comm (catalan (m + 1)), hc]
      _ = _ := by rw [← hr]; ring
  have he' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 2) he
  omega

theorem secondDiagonal_catalan_succ (n : ℕ) :
    catalan (n + 2) = catalan (n + 1) + CaldwellSecondDiagonal.birthCount n := by
  cases n with
  | zero => simp [catalan_two, catalan_one, CaldwellSecondDiagonal.birthCount]
  | succ k =>
    let a := 2 * (k + 2)
    rw [show k + 1 + 2 = k + 2 + 1 by omega, catalan_choose_sub (k + 2),
      catalan_choose_sub (k + 1)]
    unfold CaldwellSecondDiagonal.birthCount
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    change (a + 2).choose (k + 3) - (a + 2).choose (k + 2) =
      a.choose (k + 2) - a.choose (k + 1) + (a.choose (k + 1) - a.choose k)
    have hbig : (a + 2).choose (k + 3) =
        a.choose (k + 3) + 2 * a.choose (k + 2) + a.choose (k + 1) := by
      rw [Nat.choose_succ_succ (a + 1) (k + 2), Nat.choose_succ_succ a (k + 1),
        Nat.choose_succ_succ a (k + 2)]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd]
      omega
    have hsmall : (a + 2).choose (k + 2) =
        a.choose (k + 2) + 2 * a.choose (k + 1) + a.choose k := by
      rw [Nat.choose_succ_succ (a + 1) (k + 1), Nat.choose_succ_succ a k,
        Nat.choose_succ_succ a (k + 1)]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd]
      omega
    have hsym : a.choose (k + 3) = a.choose (k + 1) :=
      Nat.choose_symm_of_eq_add (by dsimp [a]; omega)
    have hmono₁ : a.choose k ≤ a.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [a]; omega)
    have hmono₂ : a.choose (k + 1) ≤ a.choose (k + 2) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [a]; omega)
    omega

open PowerSeries

theorem catalan_cube_coeff (n : ℕ) :
    PowerSeries.coeff n (catalanSeries ^ 3) = CaldwellSecondDiagonal.birthCount n := by
  have hs := catalanSeries_sq_mul_X_add_one
  have hc : (catalanSeries ^ 3 * X + catalanSeries) * X + 1 = catalanSeries := by
    have h := congrArg (fun t : PowerSeries ℕ => t * (catalanSeries * X)) hs
    have hm : (catalanSeries ^ 3 * X + catalanSeries) * X = catalanSeries ^ 2 * X := by
      convert h using 1 <;> ring
    rw [hm, hs]
  have h := congrArg (PowerSeries.coeff (n + 2)) hc
  simp only [map_add, coeff_succ_mul_X, catalanSeries_coeff, coeff_one,
    show (n + 2 : ℕ) ≠ 0 by omega, ite_false, add_zero] at h
  have hbirth := secondDiagonal_catalan_succ n
  omega


theorem secondDiagonal_series_identity :
    catalanSeries ^ 3 =
      1 + (3 * X + X ^ 3 * catalanSeries ^ 3) * catalanSeries ^ 3 := by
  have h := catalanSeries_sq_mul_X_add_one
  have hmiddle : catalanSeries ^ 2 + X * catalanSeries ^ 4 = catalanSeries ^ 3 := by
    have hmul := congrArg (fun t : PowerSeries ℕ => t * catalanSeries ^ 2) h
    convert hmul using 1 <;> ring
  calc
    catalanSeries ^ 3 = (catalanSeries ^ 2 * X + 1) ^ 3 := by rw [h]
    _ = 1 + (3 * X * (catalanSeries ^ 2 + X * catalanSeries ^ 4) +
        X ^ 3 * catalanSeries ^ 3 * catalanSeries ^ 3) := by ring
    _ = _ := by rw [hmiddle]; ring

abbrev ActionLetter (d : ℕ → ℕ) := Σ k : ℕ, Fin (d k)
abbrev ActionWord (d : ℕ → ℕ) := List (ActionLetter d)

def actionWeight {d : ℕ → ℕ} (w : ActionWord d) : ℕ :=
  (w.map fun a => a.1 + 1).sum

@[simp] theorem actionWeight_nil (d : ℕ → ℕ) :
    actionWeight ([] : ActionWord d) = 0 := rfl

@[simp] theorem actionWeight_cons {d : ℕ → ℕ} (a : ActionLetter d) (w : ActionWord d) :
    actionWeight (a :: w) = a.1 + 1 + actionWeight w := rfl

@[simp] theorem actionWeight_append {d : ℕ → ℕ} (w v : ActionWord d) :
    actionWeight (w ++ v) = actionWeight w + actionWeight v := by
  simp [actionWeight]

theorem actionLength_le_weight {d : ℕ → ℕ} (w : ActionWord d) :
    w.length ≤ actionWeight w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.length_cons, actionWeight_cons]; omega

theorem actionLetter_lt_weight {d : ℕ → ℕ} {a : ActionLetter d} {w : ActionWord d}
    (h : a ∈ w) : a.1 < actionWeight w := by
  change a.1 + 1 ≤ _
  apply List.single_le_sum (fun _ _ => Nat.zero_le _) (a.1 + 1)
  exact List.mem_map_of_mem h

abbrev ActionWordsThrough (d : ℕ → ℕ) (n : ℕ) := {w : ActionWord d // actionWeight w ≤ n}
abbrev ActionWordsAt (d : ℕ → ℕ) (n : ℕ) := {w : ActionWord d // actionWeight w = n}

theorem actionWordsThrough_finite (d : ℕ → ℕ) (n : ℕ) : Finite (ActionWordsThrough d n) := by
  classical
  let B := Σ k : Fin n, Fin (d k)
  let encodeWord (w : ActionWordsThrough d n) : Fin n → Option B := fun i =>
    if h : i.val < w.val.length then
      let a := w.val.get ⟨i.val, h⟩
      have ha : a ∈ w.val := List.get_mem ..
      some ⟨⟨a.1, (actionLetter_lt_weight ha).trans_le w.property⟩, a.2⟩
    else none
  apply Finite.of_injective encodeWord
  intro w v h
  apply Subtype.ext
  have hw := (actionLength_le_weight w.val).trans w.property
  have hv := (actionLength_le_weight v.val).trans v.property
  have hlen : w.val.length = v.val.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have he := congrFun h ⟨w.val.length, hlt.trans_le hv⟩
      unfold encodeWord at he
      simp [hlt] at he
    · have he := congrFun h ⟨v.val.length, hlt.trans_le hw⟩
      unfold encodeWord at he
      simp [hlt] at he
  apply List.ext_get hlen
  intro k hkw hkv
  have he := congrFun h ⟨k, hkw.trans_le hw⟩
  simp only [encodeWord, dite_eq_left hkw, dite_eq_left hkv, Option.some.injEq] at he
  exact congrArg (fun a : B => (⟨a.1.val, a.2⟩ : ActionLetter d)) he

instance actionWordsAt_finite (d : ℕ → ℕ) (n : ℕ) : Finite (ActionWordsAt d n) := by
  have := actionWordsThrough_finite d n
  exact Finite.of_injective (fun w : ActionWordsAt d n =>
    (⟨w.val, w.property.le⟩ : ActionWordsThrough d n)) (fun _ _ h => Subtype.ext (congrArg (fun w : ActionWordsThrough d n => w.val) h))

def actionWordStepEquiv (d : ℕ → ℕ) (n : ℕ) :
    ActionWordsAt d (n + 1) ≃
      Σ k : Fin (n + 1), Fin (d k) × ActionWordsAt d (n - k) where
  toFun w := match w with
    | ⟨[], h⟩ => by simp at h
    | ⟨a :: v, h⟩ => by
      simp only [actionWeight_cons] at h
      exact ⟨⟨a.1, by omega⟩, a.2, ⟨v, by change actionWeight v = n - a.1; omega⟩⟩
  invFun q :=
    ⟨(⟨q.1.val, q.2.1⟩ : ActionLetter d) :: q.2.2.val, by
      rw [actionWeight_cons, q.2.2.property]
      have hk := q.1.isLt
      change q.1.val + 1 + (n - q.1.val) = n + 1
      omega⟩
  left_inv w := by
    rcases w with ⟨w, h⟩
    cases w with
    | nil => simp at h
    | cons a v => cases a; rfl
  right_inv q := by
    rcases q with ⟨⟨a, ha⟩, j, ⟨w, hw⟩⟩
    rfl

theorem card_actionWordsAt_succ (d : ℕ → ℕ) (n : ℕ) :
    Nat.card (ActionWordsAt d (n + 1)) =
      ∑ k : Fin (n + 1), d k * Nat.card (ActionWordsAt d (n - k)) := by
  classical
  let (k : Fin (n + 1)) : Fintype (ActionWordsAt d (n - k)) := Fintype.ofFinite _
  rw [Nat.card_congr (actionWordStepEquiv d n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Fintype.card_prod, Nat.card_eq_fintype_card]

open PowerSeries

noncomputable def secondBranchSeries : PowerSeries ℕ := C 3 + X ^ 2 * catalanSeries ^ 3

noncomputable def secondBranches (k : ℕ) : ℕ := PowerSeries.coeff k secondBranchSeries

theorem secondBranches_zero : secondBranches 0 = 3 := by
  simp [secondBranches, secondBranchSeries, pow_two]
  exact map_ofNat (PowerSeries.constantCoeff (R := ℕ)) 3

theorem secondBirths_rec (n : ℕ) :
    CaldwellSecondDiagonal.birthCount (n + 1) =
      ∑ k : Fin (n + 1), secondBranches k * CaldwellSecondDiagonal.birthCount (n - k) := by
  have he : catalanSeries ^ 3 = 1 + (secondBranchSeries * catalanSeries ^ 3) * X := by
    calc
      _ = 1 + (3 * X + X ^ 3 * catalanSeries ^ 3) * catalanSeries ^ 3 :=
        secondDiagonal_series_identity
      _ = _ := by
        unfold secondBranchSeries
        rw [map_ofNat]
        ring
  have h := congrArg (PowerSeries.coeff (n + 1)) he
  simp only [map_add, coeff_one, show (n + 1 : ℕ) ≠ 0 by omega, ite_false,
    zero_add, coeff_succ_mul_X, catalan_cube_coeff] at h
  rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i secondBranchSeries * PowerSeries.coeff j (catalanSeries ^ 3))]
  rw [Fin.sum_univ_eq_sum_range (fun k => secondBranches k * CaldwellSecondDiagonal.birthCount (n - k))]
  simp [secondBranches, catalan_cube_coeff]

theorem card_actionWordsAt_zero (d : ℕ → ℕ) : Nat.card (ActionWordsAt d 0) = 1 := by
  have : Nonempty (ActionWordsAt d 0) := ⟨⟨[], rfl⟩⟩
  have hn : ∀ w : ActionWordsAt d 0, w.val = [] := by
    intro w
    apply List.length_eq_zero_iff.mp
    simpa only [w.property, Nat.le_zero] using actionLength_le_weight w.val
  have : Subsingleton (ActionWordsAt d 0) :=
    ⟨fun u v => Subtype.ext ((hn u).trans (hn v).symm)⟩
  exact Nat.card_unique

theorem card_secondActionWords (n : ℕ) :
    Nat.card (ActionWordsAt secondBranches n) = CaldwellSecondDiagonal.birthCount n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [card_actionWordsAt_zero]; simp [CaldwellSecondDiagonal.birthCount]
    | succ n =>
      rw [card_actionWordsAt_succ, secondBirths_rec]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n - k) (by omega)]

def actionCode {d : ℕ → ℕ} (w : ActionWord d) : ℕ := Encodable.encode w

theorem actionCode_injective (d : ℕ → ℕ) : Function.Injective (@actionCode d) :=
  Encodable.encode_injective

def actionDecode (d : ℕ → ℕ) (j : ℕ) : ActionWord d :=
  (Encodable.decode (α := ActionWord d) j).getD []

@[simp] theorem actionDecode_code {d : ℕ → ℕ} (w : ActionWord d) :
    actionDecode d (actionCode w) = w := by
  simp [actionCode, actionDecode]

def actionParent (d : ℕ → ℕ) (j : ℕ) : ℕ := actionCode (actionDecode d j).tail
def actionLabel (d : ℕ → ℕ) (j : ℕ) : ℕ := actionWeight (actionDecode d j)

@[simp] theorem actionParent_code {d : ℕ → ℕ} (w : ActionWord d) :
    actionParent d (actionCode w) = actionCode w.tail := by simp [actionParent]

@[simp] theorem actionLabel_code {d : ℕ → ℕ} (w : ActionWord d) :
    actionLabel d (actionCode w) = actionWeight w := by simp [actionLabel]

theorem actionParent_iterate {d : ℕ → ℕ} (w : ActionWord d) (i : ℕ) :
    (actionParent d)^[i] (actionCode w) = actionCode (w.drop i) := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, actionParent_code, ih, List.drop_tail]

noncomputable def actionVertices (d : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  let _ := actionWordsThrough_finite d n
  let _ := Fintype.ofFinite (ActionWordsThrough d n)
  Finset.univ.map ⟨fun w : ActionWordsThrough d n => actionCode w.val,
    fun _ _ h => Subtype.ext (actionCode_injective d h)⟩

theorem mem_actionVertices {d : ℕ → ℕ} {n j : ℕ} :
    j ∈ actionVertices d n ↔ ∃ w : ActionWord d, actionWeight w ≤ n ∧ actionCode w = j := by
  unfold actionVertices
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, _, h⟩
    exact ⟨w.val, w.property, h⟩
  · rintro ⟨w, hn, rfl⟩
    exact ⟨⟨w, hn⟩, by simp, rfl⟩

@[simp] theorem code_mem_actionVertices {d : ℕ → ℕ} {n : ℕ} {w : ActionWord d} :
    actionCode w ∈ actionVertices d n ↔ actionWeight w ≤ n := by
  rw [mem_actionVertices]
  constructor
  · rintro ⟨v, hn, hv⟩
    exact (actionCode_injective d hv) ▸ hn
  · exact fun h => ⟨w, h, rfl⟩

theorem actionVertices_zero (d : ℕ → ℕ) :
    actionVertices d 0 = {actionCode ([] : ActionWord d)} := by
  ext j
  rw [mem_actionVertices, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := Nat.eq_zero_of_le_zero ((actionLength_le_weight w).trans hw)
    rw [List.length_eq_zero_iff.mp h]
  · rintro rfl
    exact ⟨[], by simp, rfl⟩

def actionBirthsEquiv (d : ℕ → ℕ) (n : ℕ) :
    {j : ℕ // j ∈ actionVertices d (n + 1) \ actionVertices d n} ≃ ActionWordsAt d (n + 1) where
  toFun j := ⟨actionDecode d j.val, by
    rcases Finset.mem_sdiff.mp j.property with ⟨hc, hp⟩
    obtain ⟨w, hle, hcode⟩ := mem_actionVertices.mp hc
    have hdecode : actionDecode d j.val = w := by rw [← hcode, actionDecode_code]
    rw [hdecode]
    have hgt : ¬ actionWeight w ≤ n := fun hn =>
      hp (mem_actionVertices.mpr ⟨w, hn, hcode⟩)
    omega⟩
  invFun w := ⟨actionCode w.val, by
    rw [Finset.mem_sdiff, code_mem_actionVertices, code_mem_actionVertices, w.property]
    omega⟩
  left_inv j := by
    obtain ⟨w, _, hw⟩ := mem_actionVertices.mp (Finset.mem_sdiff.mp j.property).1
    apply Subtype.ext
    change actionCode (actionDecode d j.val) = _
    rw [← hw, actionDecode_code]
  right_inv w := by
    apply Subtype.ext
    exact actionDecode_code w.val

theorem actionBirths_card (d : ℕ → ℕ) (n : ℕ) :
    (actionVertices d (n + 1) \ actionVertices d n).card = Nat.card (ActionWordsAt d (n + 1)) := by
  rw [← Nat.card_congr (actionBirthsEquiv d n), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem actionVertices_tree {d : ℕ → ℕ} {n j : ℕ} (h : j ∈ actionVertices d n) :
    actionParent d j ∈ actionVertices d n ∧
      ∃ i : ℕ, (actionParent d)^[i] j = actionCode ([] : ActionWord d) := by
  obtain ⟨w, hw, rfl⟩ := mem_actionVertices.mp h
  simp only [actionParent_code, code_mem_actionVertices]
  refine ⟨?_, ⟨w.length, by simp [actionParent_iterate]⟩⟩
  cases w with
  | nil => simp
  | cons a w =>
    rw [List.tail_cons]
    simp only [actionWeight_cons] at hw
    omega

theorem actionSuffix_iff {d : ℕ → ℕ} (u v : ActionWord d) :
    (∃ i, (actionParent d)^[i] (actionCode u) = actionCode v) ↔
      ∃ t, t ++ v = u := by
  constructor
  · rintro ⟨i, hi⟩
    have hdrop := actionCode_injective d (by simpa only [actionParent_iterate] using hi)
    exact ⟨u.take i, by rw [← hdrop, List.take_append_drop]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.length, by simp [actionParent_iterate]⟩

theorem actionSuffix_stage {d : ℕ → ℕ} {n : ℕ} {v : ActionWord d} (hv : actionWeight v ≤ n) :
    CaldwellSecondDiagonal.HasShiftedSubtree (actionVertices d (n - actionWeight v))
      (actionVertices d n) (actionCode ([] : ActionWord d)) (actionParent d) (actionLabel d)
      (actionCode v) := by
  classical
  let prefixWord := fun j : ℕ => actionDecode d j
  let mapVertex :
      {j : ℕ // j ∈ actionVertices d (n - actionWeight v)} →
        {j : ℕ // CaldwellSecondDiagonal.IsSubtreeVertex (actionVertices d n)
          (actionParent d) (actionCode v) j} := fun j => ⟨actionCode (prefixWord j.val ++ v), by
    rcases mem_actionVertices.mp j.property with ⟨t, ht, hj⟩
    have hdecode : prefixWord j.val = t := by rw [← hj]; exact actionDecode_code t
    change actionCode (prefixWord j.val ++ v) ∈ _ ∧ _
    rw [hdecode, code_mem_actionVertices, actionWeight_append, actionSuffix_iff]
    exact ⟨by omega, t, rfl⟩⟩
  have hmap (u : ActionWord d) (hu : actionWeight u ≤ n - actionWeight v) :
      (mapVertex ⟨actionCode u, code_mem_actionVertices.mpr hu⟩).val =
        actionCode (u ++ v) := by
    change actionCode (actionDecode d (actionCode u) ++ v) = _
    rw [actionDecode_code]
  have hb : Function.Bijective mapVertex := by
    constructor
    · intro j k h
      obtain ⟨u, hu, hju⟩ := mem_actionVertices.mp j.property
      obtain ⟨w, hw, hkw⟩ := mem_actionVertices.mp k.property
      have he := congrArg Subtype.val h
      change actionCode (actionDecode d j.val ++ v) = actionCode (actionDecode d k.val ++ v) at he
      rw [← hju, ← hkw, actionDecode_code, actionDecode_code] at he
      have huv : u ++ v = w ++ v := actionCode_injective d he
      have heq : u = w := List.append_cancel_right huv
      exact Subtype.ext (hju.symm.trans (hkw ▸ congrArg actionCode heq))
    · intro j
      obtain ⟨u, hu, hj⟩ := mem_actionVertices.mp j.property.1
      have hreach := j.property.2
      rw [← hj, actionSuffix_iff] at hreach
      obtain ⟨t, htu⟩ := hreach
      rw [← htu, actionWeight_append] at hu
      have ht : actionWeight t ≤ n - actionWeight v := by omega
      refine ⟨⟨actionCode t, code_mem_actionVertices.mpr ht⟩, Subtype.ext ?_⟩
      rw [hmap t ht, htu, hj]
  let f := Equiv.ofBijective mapVertex hb
  refine ⟨f, ⟨⟨actionCode ([] : ActionWord d), code_mem_actionVertices.mpr (by simp)⟩,
    rfl, by change actionCode (actionDecode d (actionCode ([] : ActionWord d)) ++ v) = _; simp⟩,
    ?_, ?_⟩
  · intro j k
    obtain ⟨u, hu, hju⟩ := mem_actionVertices.mp j.property
    obtain ⟨w, hw, hkw⟩ := mem_actionVertices.mp k.property
    change CaldwellSecondDiagonal.IsEdge _ _ j.val k.val ↔
      CaldwellSecondDiagonal.IsEdge _ _
        (actionCode (actionDecode d j.val ++ v)) (actionCode (actionDecode d k.val ++ v))
    rw [← hju, ← hkw, actionDecode_code, actionDecode_code]
    unfold CaldwellSecondDiagonal.IsEdge
    simp only [actionParent_code, (actionCode_injective d).eq_iff]
    cases w with
    | nil =>
      rw [List.nil_append]
      constructor
      · simp
      · rintro ⟨_, he⟩
        have hl := congrArg List.length he
        cases v with
        | nil => simp_all
        | cons a v => simp at hl; omega
    | cons a w =>
      simp only [List.cons_append, List.tail_cons, List.append_cancel_right_eq]
      have hn₁ : actionCode (a :: w) ≠ actionCode [] := fun h =>
        List.cons_ne_nil _ _ (actionCode_injective d h)
      have hn₂ : actionCode (a :: (w ++ v)) ≠ actionCode [] := fun h =>
        List.cons_ne_nil _ _ (actionCode_injective d h)
      simp [hn₁, hn₂]
  · intro j
    obtain ⟨u, _, hju⟩ := mem_actionVertices.mp j.property
    change actionLabel d (actionCode (actionDecode d j.val ++ v)) =
      actionLabel d j.val + actionLabel d (actionCode v)
    rw [← hju, actionDecode_code]
    simp

theorem actionLeaf_stage {d : ℕ → ℕ} (hd : 0 < d 0) {n j : ℕ}
    (hj : j ∈ actionVertices d n)
    (hleaf : ∀ w ∈ actionVertices d n,
      ¬ CaldwellSecondDiagonal.IsEdge (actionCode ([] : ActionWord d)) (actionParent d) j w) :
    actionLabel d j = n := by
  obtain ⟨v, hv, rfl⟩ := mem_actionVertices.mp hj
  rw [actionLabel_code]
  by_contra h
  let a : ActionLetter d := ⟨0, ⟨0, hd⟩⟩
  have hw : actionCode (a :: v) ∈ actionVertices d n := by
    rw [code_mem_actionVertices, actionWeight_cons]
    change 1 + actionWeight v ≤ n
    omega
  apply hleaf _ hw
  exact ⟨fun he => List.cons_ne_nil _ _ (actionCode_injective d he), by simp⟩

theorem wishpool_solution : wishpool_target_prop := by
  let d := secondBranches
  refine ⟨actionVertices d, actionCode ([] : ActionWord d), actionParent d, actionLabel d,
    actionVertices_zero d, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, by rw [actionBirths_card, card_secondActionWords], ?_⟩
    · intro j hj
      obtain ⟨w, hw, hj⟩ := mem_actionVertices.mp hj
      exact mem_actionVertices.mpr ⟨w, hw.trans (Nat.le_succ n), hj⟩
    · intro j hj
      obtain ⟨hadd, hprev⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨w, hw, rfl⟩ := mem_actionVertices.mp hadd
      rw [actionLabel_code]
      rw [code_mem_actionVertices] at hprev
      omega
  · exact fun _ _ => actionVertices_tree
  · intro n j hj
    obtain ⟨v, hv, rfl⟩ := mem_actionVertices.mp hj
    exact ⟨n - actionWeight v, Nat.sub_le _ _, actionSuffix_stage hv⟩
  · intro n j hj hleaf
    exact actionLeaf_stage (by change 0 < secondBranches 0; rw [secondBranches_zero]; decide) hj hleaf
