import Target
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
This formalizes the alternating gap map in the frozen target. The insertion
classification used below comes from Elizalde–Luo, arXiv:2412.00336v6, Theorem 2.6.
-/

namespace NonnestingFibonacci

open List

/-- Inserting a specified letter either supplies an entry of a sublist or is skipped. -/
private theorem sublist_insert_iff {l A B : List ℕ} {M : ℕ} :
    l <+ A ++ M :: B ↔
      l <+ A ++ B ∨ ∃ left right, l = left ++ M :: right ∧ left <+ A ∧ right <+ B := by
  constructor
  · intro h
    obtain ⟨left, tail, rfl, hl, hr⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hr with ht | ⟨right, rfl, ht⟩
    · exact Or.inl (hl.append ht)
    · exact Or.inr ⟨left, right, rfl, hl, ht⟩
  · rintro (h | ⟨left, right, rfl, hl, hr⟩)
    · exact h.trans ((List.Sublist.refl A).append (List.sublist_cons_self _ _))
    · exact hl.append (hr.cons_cons M)

private theorem filter_split {A B : List ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, x ≤ m) (hB : ∀ x ∈ B, x ≤ m) :
    (A ++ (m + 1) :: B).filter (fun x => x ≤ m) = A ++ B := by
  simp [List.filter_eq_self.2 (fun x hx => decide_eq_true (hA x hx)),
    List.filter_eq_self.2 (fun x hx => decide_eq_true (hB x hx))]

/-- A split at the first copy of a distinguished letter is unique. -/
private theorem first_split {M : ℕ} {A B C D : List ℕ}
    (hA : M ∉ A) (hC : M ∉ C) (h : A ++ M :: B = C ++ M :: D) :
    A = C ∧ B = D := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using h
    | cons c C =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hC (by simp [h.1])).elim
  | cons a A ih =>
    cases C with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hA (by simp [h.1])).elim
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih (fun hn => hA (List.mem_cons_of_mem _ hn))
        (fun hn => hC (List.mem_cons_of_mem _ hn)) h.2
      exact ⟨by rw [h.1], rfl⟩

private theorem marked_sublist {M : ℕ} {l r A B : List ℕ}
    (hl : M ∉ l) (hA : M ∉ A) :
    l ++ M :: r <+ A ++ M :: B ↔
      l ++ M :: r <+ A ++ B ∨ l <+ A ∧ r <+ B := by
  rw [sublist_insert_iff]
  constructor
  · rintro (h | ⟨l', r', he, hL, hR⟩)
    · exact Or.inl h
    · obtain ⟨rfl, rfl⟩ := first_split hl (fun hm => hA (hL.subset hm)) he
      exact Or.inr ⟨hL, hR⟩
  · rintro (h | ⟨hL, hR⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, r, rfl, hL, hR⟩

private theorem sublist_of_omits_mark {M : ℕ} {l A B : List ℕ} (hl : M ∉ l)
    (h : l <+ A ++ M :: B) : l <+ A ++ B := by
  rcases sublist_insert_iff.mp h with h | ⟨l', r', he, _, _⟩
  · exact h
  · exact (hl (by simp [he])).elim

private theorem absent_mark_not_sublist {M : ℕ} {l A : List ℕ}
    (hl : M ∈ l) (hA : M ∉ A) : ¬ l <+ A :=
  fun h => hA (h.subset hl)

private theorem singleton_marked_iff {M : ℕ} {l r A B C : List ℕ}
    (hl : M ∉ l) (hr : M ∉ r) (ha : M ∉ A) (hb : M ∉ B) (hc : M ∉ C) :
    l ++ M :: r <+ A ++ M :: (B ++ M :: C) ↔
      l <+ A ∧ r <+ B ++ C ∨ l <+ A ++ B ∧ r <+ C := by
  rw [marked_sublist hl ha]
  have hoff : l ++ M :: r <+ (A ++ B) ++ M :: C ↔ l <+ A ++ B ∧ r <+ C := by
    rw [marked_sublist hl (by simp [ha, hb]), or_iff_right]
    exact absent_mark_not_sublist (M := M) (by simp) (by simp [ha, hb, hc])
  simp only [List.append_assoc] at hoff
  rw [hoff]
  constructor
  · rintro (h | ⟨hL, hR⟩)
    · exact Or.inr h
    · exact Or.inl ⟨hL, sublist_of_omits_mark hr hR⟩
  · rintro (⟨hL, hR⟩ | h)
    · exact Or.inr ⟨hL, hR.trans ((List.Sublist.refl B).append (List.sublist_cons_self _ _))⟩
    · exact Or.inl h

private theorem double_marked_iff {M : ℕ} {l b r A B C : List ℕ}
    (hl : M ∉ l) (hm : M ∉ b) (ha : M ∉ A) (hb : M ∉ B) (hc : M ∉ C) :
    l ++ M :: (b ++ M :: r) <+ A ++ M :: (B ++ M :: C) ↔
      l <+ A ∧ b <+ B ∧ r <+ C := by
  rw [marked_sublist hl ha, or_iff_right]
  · rw [marked_sublist hm hb, or_iff_right]
    exact absent_mark_not_sublist (M := M) (by simp) (by simp [hb, hc])
  · intro h
    have h' : l ++ M :: (b ++ M :: r) <+ (A ++ B) ++ M :: C := by
      simpa only [List.append_assoc] using h
    rcases (marked_sublist hl (by simp [ha, hb])).mp h' with h' | ⟨_, hr⟩
    · exact absent_mark_not_sublist (M := M) (by simp) (by simp [ha, hb, hc]) h'
    · exact absent_mark_not_sublist (M := M) (by simp) hc hr


private def Avoids (w : List ℕ) : Prop :=
  (∀ a b : ℕ, a ≠ b → ¬ ([a, b, b, a] <+ w)) ∧
  (∀ a b c : ℕ, a < b → b < c → ¬ ([a, c, b] <+ w) ∧ ¬ ([b, a, c] <+ w))

/-- Conditions that rule out forbidden patterns involving the newly inserted maximum. -/
private structure GapOrder (A B C : List ℕ) : Prop where
  increasing : (A ++ B).Pairwise (· ≤ ·)
  first_ge : ∀ x ∈ A, ∀ y ∈ B ++ C, y ≤ x
  second_ge : ∀ x ∈ A ++ B, ∀ y ∈ C, y ≤ x
  disjoint : ∀ x ∈ A, x ∉ C
  between_nodup : B.Nodup

private theorem erase_two_of_omits_mark {M : ℕ} {p A B C : List ℕ} (hp : M ∉ p)
    (h : p <+ A ++ M :: (B ++ M :: C)) : p <+ A ++ B ++ C := by
  have h' : p <+ (A ++ B) ++ M :: C := by
    simpa only [List.append_assoc] using sublist_of_omits_mark hp h
  exact sublist_of_omits_mark hp h'

private theorem small_sublist {M : ℕ} {p w : List ℕ}
    (hw : ∀ x ∈ w, x ≤ M) (h : p <+ w) {x : ℕ} (hx : x ∈ p) : x ≤ M :=
  hw x (h.subset hx)

private theorem gap_order_of_avoids {M : ℕ} {A B C : List ℕ}
    (hA : ∀ x ∈ A, x < M) (hB : ∀ x ∈ B, x < M) (hC : ∀ x ∈ C, x < M)
    (h : Avoids (A ++ M :: (B ++ M :: C))) : GapOrder A B C := by
  have ha : M ∉ A := fun hm => (Nat.lt_irrefl M) (hA M hm)
  have hb : M ∉ B := fun hm => (Nat.lt_irrefl M) (hB M hm)
  have hc : M ∉ C := fun hm => (Nat.lt_irrefl M) (hC M hm)
  refine ⟨List.pairwise_of_forall_sublist ?_, ?_, ?_, ?_, List.pairwise_of_forall_sublist ?_⟩
  · intro x y hxy
    by_contra! hyx
    have hx : x ∈ A ++ B := hxy.subset (by simp)
    have hxM := (List.mem_append.mp hx).elim (hA x) (hB x)
    have hy : y ∈ A ++ B := hxy.subset (by simp)
    have hyM := (List.mem_append.mp hy).elim (hA y) (hB y)
    have hsub : [x, y] ++ M :: [] <+ A ++ M :: (B ++ M :: C) :=
      (singleton_marked_iff (by simp; omega) (by simp) ha hb hc).2
        (Or.inr ⟨hxy, List.nil_sublist _⟩)
    exact (h.2 y x M hyx hxM).2 hsub
  · intro x hx y hy
    by_contra! hxy
    have hsub : [x] ++ M :: [y] <+ A ++ M :: (B ++ M :: C) :=
      (singleton_marked_iff (by simp [Nat.ne_of_gt (hA x hx)]) (by simp [Nat.ne_of_gt
        ((List.mem_append.mp hy).elim (hB y) (hC y))]) ha hb hc).2
        (Or.inl ⟨List.singleton_sublist.2 hx, List.singleton_sublist.2 hy⟩)
    exact (h.2 x y M hxy ((List.mem_append.mp hy).elim (hB y) (hC y))).1 hsub
  · intro x hx y hy
    by_contra! hxy
    have hsub : [x] ++ M :: [y] <+ A ++ M :: (B ++ M :: C) :=
      (singleton_marked_iff (by simp [Nat.ne_of_gt
        ((List.mem_append.mp hx).elim (hA x) (hB x))])
        (by simp [Nat.ne_of_gt (hC y hy)]) ha hb hc).2
        (Or.inr ⟨List.singleton_sublist.2 hx, List.singleton_sublist.2 hy⟩)
    exact (h.2 x y M hxy (hC y hy)).1 hsub
  · intro x hx hx'
    have hsub : [x] ++ M :: ([] ++ M :: [x]) <+ A ++ M :: (B ++ M :: C) :=
      (double_marked_iff (by simp [Nat.ne_of_gt (hA x hx)]) (by simp) ha hb hc).2
        ⟨List.singleton_sublist.2 hx, List.nil_sublist _, List.singleton_sublist.2 hx'⟩
    exact h.1 x M (Nat.ne_of_lt (hA x hx)) hsub
  · intro x y hxy he
    subst y
    have hsub : [] ++ M :: ([x, x] ++ M :: []) <+ A ++ M :: (B ++ M :: C) :=
      (double_marked_iff (by simp) (by simp [Nat.ne_of_gt (hB x (hxy.subset (by simp)))])
        ha hb hc).2 ⟨List.nil_sublist _, hxy, List.nil_sublist _⟩
    exact h.1 M x (Nat.ne_of_gt (hB x (hxy.subset (by simp)))) hsub

private theorem avoids_insert {M : ℕ} {A B C : List ℕ}
    (hA : ∀ x ∈ A, x < M) (hB : ∀ x ∈ B, x < M) (hC : ∀ x ∈ C, x < M)
    (h : Avoids (A ++ B ++ C)) (hg : GapOrder A B C) :
    Avoids (A ++ M :: (B ++ M :: C)) := by
  have ha : M ∉ A := fun hm => (Nat.lt_irrefl M) (hA M hm)
  have hb : M ∉ B := fun hm => (Nat.lt_irrefl M) (hB M hm)
  have hc : M ∉ C := fun hm => (Nat.lt_irrefl M) (hC M hm)
  have hw : ∀ x ∈ A ++ M :: (B ++ M :: C), x ≤ M := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx | rfl | hx
    · exact (hA x hx).le
    · exact le_rfl
    · exact (hB x hx).le
    · exact le_rfl
    · exact (hC x hx).le
  refine ⟨?_, ?_⟩
  · intro a b hab hsub
    by_cases ham : a = M
    · subst a
      have hs : [] ++ M :: ([b, b] ++ M :: []) <+ A ++ M :: (B ++ M :: C) := hsub
      have hbb := ((double_marked_iff (by simp) (by simp [hab]) ha hb hc).1 hs).2.1
      exact hg.between_nodup.forall_sublist hbb rfl
    by_cases hbm : b = M
    · subst b
      have hs : [a] ++ M :: ([] ++ M :: [a]) <+ A ++ M :: (B ++ M :: C) := hsub
      obtain ⟨hleft, _, hright⟩ := (double_marked_iff (by simpa using Ne.symm hab)
        (by simp) ha hb hc).1 hs
      exact hg.disjoint a (List.singleton_sublist.1 hleft) (List.singleton_sublist.1 hright)
    exact h.1 a b hab (erase_two_of_omits_mark (by simp [Ne.symm ham, Ne.symm hbm]) hsub)
  · intro a b c hab hbc
    constructor
    · intro hsub
      have hcM := small_sublist hw hsub (show c ∈ [a, c, b] by simp)
      by_cases he : c = M
      · subst c
        have hs : [a] ++ M :: [b] <+ A ++ M :: (B ++ M :: C) := hsub
        rcases (singleton_marked_iff (by simp; omega) (by simp [Nat.ne_of_gt hbc])
          ha hb hc).1 hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · exact (Nat.not_le_of_lt hab) (hg.first_ge _ (List.singleton_sublist.1 hl)
            _ (List.singleton_sublist.1 hr))
        · exact (Nat.not_le_of_lt hab) (hg.second_ge _ (List.singleton_sublist.1 hl)
            _ (List.singleton_sublist.1 hr))
      exact (h.2 a b c hab hbc).1
        (erase_two_of_omits_mark (by simp; omega) hsub)
    · intro hsub
      have hcM := small_sublist hw hsub (show c ∈ [b, a, c] by simp)
      by_cases he : c = M
      · subst c
        have hs : [b, a] ++ M :: [] <+ A ++ M :: (B ++ M :: C) := hsub
        rcases (singleton_marked_iff (by simp; omega) (by simp) ha hb hc).1 hs with
          ⟨hl, _⟩ | ⟨hl, _⟩
        · exact (Nat.not_le_of_lt hab) (hg.increasing.forall_sublist
            (hl.trans (List.sublist_append_left _ _)))
        · exact (Nat.not_le_of_lt hab) (hg.increasing.forall_sublist hl)
      exact (h.2 a b c hab hbc).2
        (erase_two_of_omits_mark (by simp; omega) hsub)


private theorem middle_singleton {m : ℕ} {A B C : List ℕ} (hg : GapOrder A B C)
    (hB : B ≠ [])
    (hcount : ∀ x ∈ A ++ B ++ C, (A ++ B ++ C).count x = 2)
    (hmax : ∀ x ∈ A ++ B ++ C, x ≤ m) (hm : m ∈ A ++ B ++ C) :
    B = [m] ∧ (A = [] ∨ A = [m]) := by
  have hbOne : ∀ x ∈ B, B.count x = 1 := by
    intro x hx
    have hle := List.nodup_iff_count_le_one.mp hg.between_nodup x
    have hpos := List.count_pos_iff.2 hx
    omega
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a = b := by
    intro a ha b hb
    exact Nat.le_antisymm ((List.pairwise_append.mp hg.increasing).2.2 a ha b hb)
      (hg.first_ge a ha b (List.mem_append_left _ hb))
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hB
  have hb : b ∈ b :: bs := by simp
  have hBsame : ∀ x ∈ b :: bs, x = b := by
    intro x hx
    cases A with
    | nil =>
      have hBC : ∀ y ∈ b :: bs, y ∈ C := by
        intro y hy
        have h := hcount y (List.mem_append_left _ (List.mem_append_right _ hy))
        have hOne := hbOne y hy
        simp only [List.nil_append, List.count_append] at h
        exact List.count_pos_iff.mp (by omega)
      exact Nat.le_antisymm
        (hg.second_ge b (by simp) x (hBC x hx))
        (hg.second_ge x (by simpa using hx) b (hBC b hb))
    | cons a A =>
      exact (hAB a (by simp) x hx).symm.trans (hAB a (by simp) b hb)
  have hbs : bs = [] := by
    by_contra hne
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hxb := hBsame x (by simp)
    subst x
    simpa using hg.between_nodup
  subst bs
  have hbmax : b = m := by
    refine Nat.le_antisymm (hmax b (by simp)) ?_
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | rfl) | hm
    · exact (hAB m hm b hb).le
    · exact le_rfl
    · exact hg.second_ge b (by simp) m hm
  subst b
  refine ⟨rfl, ?_⟩
  cases A with
  | nil => exact Or.inl rfl
  | cons a A =>
    have ha := hAB a (by simp) m (by simp)
    subst a
    right
    congr 1
    by_contra hne
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
    have ha := hAB a (by simp) m (by simp)
    subst a
    have hc := hcount m (by simp)
    simp [List.count_append] at hc

private theorem split_first_max {M : ℕ} {w : List ℕ} (hw : M ∈ w) :
    ∃ A B, M ∉ A ∧ w = A ++ M :: B := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
    by_cases h : x = M
    · subst x
      exact ⟨[], xs, by simp, rfl⟩
    · obtain ⟨A, B, ha, rfl⟩ := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm h))
      exact ⟨x :: A, B, by simp [ha, Ne.symm h], rfl⟩

/-- The two copies of the old maximum lie at the end of a nonempty left gap. -/
private theorem left_ends_max_pair {m : ℕ} {A C : List ℕ}
    (hg : GapOrder A [] C) (hA : A ≠ [])
    (hcount : (A ++ C).count m = 2)
    (hmax : ∀ x ∈ A ++ C, x ≤ m) :
    ∃ U, m ∉ U ∧ A = U ++ [m, m] := by
  have hm : m ∈ A ++ C := List.count_pos_iff.mp (by omega)
  have hmA : m ∈ A := by
    rcases List.mem_append.mp hm with h | h
    · exact h
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hA
      have hx : x = m := Nat.le_antisymm (hmax x (by simp)) (hg.second_ge x (by simp) m h)
      simp [hx]
  have hmC : m ∉ C := hg.disjoint m hmA
  have hCA : C.count m = 0 := List.count_eq_zero.mpr hmC
  have hAA : A.count m = 2 := by simpa [List.count_append, hCA] using hcount
  have hmA' : m ∈ A := List.count_pos_iff.mp (by omega)
  obtain ⟨U, T, hu, rfl⟩ := split_first_max hmA'
  have hT : ∀ x ∈ T, x = m := by
    intro x hx
    refine Nat.le_antisymm (hmax x (by simp [hx])) ?_
    have hs : (U ++ m :: T).Pairwise (· ≤ ·) := by simpa using hg.increasing
    have ht := (List.pairwise_append.mp hs).2.1
    exact (List.pairwise_cons.mp ht).1 x hx
  have hcountT : T.count m = 1 := by
    have hz := List.count_eq_zero.mpr hu
    simp [List.count_append, hz] at hAA
    omega
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem (List.count_pos_iff.mp (show 0 < T.count m by omega)))
  have hxm := hT x (by simp)
  subst x
  have hxs : m ∉ xs := List.count_eq_zero.mp (by
    simp only [List.count_cons, BEq.rfl, ite_true] at hcountT
    omega)
  have : xs = [] := by
    by_contra h
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
    exact hxs (by simp [hT x (by simp)])
  subst xs
  exact ⟨U, hu, rfl⟩


private def doubled (n : ℕ) : List ℕ :=
  (List.range' 1 n).flatMap fun x => [x, x]

private theorem doubled_succ (n : ℕ) : doubled (n + 1) = doubled n ++ [n + 1, n + 1] := by
  simp [doubled, List.range'_concat, Nat.add_comm]

private theorem mem_doubled {x n : ℕ} : x ∈ doubled n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [doubled, List.mem_range'_1]
  omega

private theorem count_doubled (x n : ℕ) : (doubled n).count x = if 1 ≤ x ∧ x ≤ n then 2 else 0 := by
  induction n with
  | zero =>
    change 0 = _
    split <;> omega
  | succ n ih =>
    rw [doubled_succ, List.count_append, ih]
    by_cases he : x = n + 1
    · subst x
      have h : 1 ≤ n + 1 := by omega
      simp [h]
    · have hiff : (1 ≤ x ∧ x ≤ n + 1) ↔ 1 ≤ x ∧ x ≤ n := by omega
      simp [hiff, Ne.symm he]

private theorem word_mem_bounds {n : ℕ} {w : List ℕ}
    (hw : w ∈ nonnesting132213Words n) {x : ℕ} (hx : x ∈ w) :
    1 ≤ x ∧ x ≤ n :=
  mem_doubled.mp (hw.1.mem_iff.mp hx)

private theorem word_count {n : ℕ} {w : List ℕ} (hw : w ∈ nonnesting132213Words n)
    {x : ℕ} (hx : 1 ≤ x ∧ x ≤ n) : w.count x = 2 := by
  rw [hw.1.count_eq x]
  change (doubled n).count x = 2
  simp [count_doubled, hx]

private theorem split_double_max {M : ℕ} {w : List ℕ} (hw : w.count M = 2) :
    ∃ A B C, M ∉ A ∧ M ∉ B ∧ M ∉ C ∧ w = A ++ M :: (B ++ M :: C) := by
  obtain ⟨A, T, ha, rfl⟩ := split_first_max (List.count_pos_iff.mp (by omega : 0 < w.count M))
  have ha0 := List.count_eq_zero.mpr ha
  have ht : T.count M = 1 := by
    simp [List.count_append, ha0] at hw
    omega
  obtain ⟨B, C, hb, rfl⟩ := split_first_max (List.count_pos_iff.mp (by omega : 0 < T.count M))
  have hb0 := List.count_eq_zero.mpr hb
  have hc : M ∉ C := List.count_eq_zero.mp (by
    simp [List.count_append, hb0] at ht
    omega)
  exact ⟨A, B, C, ha, hb, hc, rfl⟩

private theorem word_split {n : ℕ} {w : List ℕ}
    (hw : w ∈ nonnesting132213Words (n + 1)) :
    ∃ A B C, (∀ x ∈ A, x ≤ n) ∧ (∀ x ∈ B, x ≤ n) ∧ (∀ x ∈ C, x ≤ n) ∧
      w = A ++ (n + 1) :: (B ++ (n + 1) :: C) := by
  obtain ⟨A, B, C, ha, hb, hc, rfl⟩ := split_double_max
    (word_count hw (x := n + 1) ⟨by omega, le_rfl⟩)
  have hbound : ∀ L : List ℕ, L <+ A ++ (n + 1) :: (B ++ (n + 1) :: C) →
      n + 1 ∉ L → ∀ x ∈ L, x ≤ n := by
    intro L hs hM x hx
    have h := (word_mem_bounds hw (hs.subset hx)).2
    have hxM : x ≠ n + 1 := fun he => hM (he ▸ hx)
    omega
  refine ⟨A, B, C, ?_, ?_, ?_, rfl⟩
  · exact hbound A (List.sublist_append_left _ _) ha
  · exact hbound B (List.sublist_append_of_sublist_right ((List.sublist_append_left _ _).cons _)) hb
  · exact hbound C (List.sublist_append_of_sublist_right
      ((List.sublist_append_of_sublist_right (List.sublist_cons_self _ _)).cons _)) hc

private theorem perm_after_inserting {M : ℕ} (A B C : List ℕ) :
    (A ++ M :: (B ++ M :: C)).Perm ((A ++ B ++ C) ++ [M, M]) := by
  calc
    _ ~ M :: (A ++ B ++ M :: C) := by
      simpa only [List.append_assoc] using
        (List.perm_middle (a := M) (l₁ := A) (l₂ := B ++ M :: C))
    _ ~ M :: M :: (A ++ B ++ C) := by
      apply List.Perm.cons
      simpa only [List.append_assoc] using
        (List.perm_middle (a := M) (l₁ := A ++ B) (l₂ := C))
    _ ~ _ := List.perm_append_comm (l₁ := [M, M]) (l₂ := A ++ B ++ C)

private theorem closes_under_insertion {n : ℕ} {A B C : List ℕ}
    (hA : ∀ x ∈ A, x ≤ n) (hB : ∀ x ∈ B, x ≤ n) (hC : ∀ x ∈ C, x ≤ n) :
    A ++ (n + 1) :: (B ++ (n + 1) :: C) ∈ nonnesting132213Words (n + 1) ↔
      A ++ B ++ C ∈ nonnesting132213Words n ∧ GapOrder A B C := by
  have hA' : ∀ x ∈ A, x < n + 1 := fun x hx => Nat.lt_succ_of_le (hA x hx)
  have hB' : ∀ x ∈ B, x < n + 1 := fun x hx => Nat.lt_succ_of_le (hB x hx)
  have hC' : ∀ x ∈ C, x < n + 1 := fun x hx => Nat.lt_succ_of_le (hC x hx)
  have hp := perm_after_inserting (M := n + 1) A B C
  constructor
  · intro h
    have hperm : (A ++ B ++ C).Perm (doubled n) := by
      have hw : (A ++ (n + 1) :: (B ++ (n + 1) :: C)).Perm (doubled (n + 1)) := h.1
      rw [doubled_succ] at hw
      exact (List.perm_append_right_iff _).mp (hp.symm.trans hw)
    have hsub : A ++ B ++ C <+ A ++ (n + 1) :: (B ++ (n + 1) :: C) := by
      rw [List.append_assoc]
      exact (List.Sublist.refl A).append
        (((List.Sublist.refl B).append (List.sublist_cons_self _ _)).cons _)
    refine ⟨⟨hperm, ?_, ?_⟩, gap_order_of_avoids hA' hB' hC' h.2⟩
    · intro a b hab hs
      exact h.2.1 a b hab (hs.trans hsub)
    · intro a b c hab hbc
      exact ⟨fun hs => (h.2.2 a b c hab hbc).1 (hs.trans hsub),
        fun hs => (h.2.2 a b c hab hbc).2 (hs.trans hsub)⟩
  · rintro ⟨h, hg⟩
    refine ⟨?_, avoids_insert hA' hB' hC' h.2 hg⟩
    change _ ~ doubled (n + 1)
    rw [doubled_succ]
    exact hp.trans (h.1.append_right _)


/-- The four possible placements relative to the two copies of the previous maximum. -/
private def GapChoice (m : ℕ) (U V W A B C : List ℕ) : Prop :=
  (A = [] ∧ B = [] ∧ C = U ++ m :: (V ++ m :: W)) ∨
  (V = [] ∧ A = U ++ [m, m] ∧ B = [] ∧ C = W) ∨
  (U = [] ∧ A = [] ∧ B = [m] ∧ C = V ++ m :: W) ∨
  (U = [] ∧ V = [] ∧ A = [m] ∧ B = [m] ∧ C = W)

private theorem gap_choice_of_order {n : ℕ} {U V W A B C : List ℕ}
    (hu : n + 1 ∉ U) (hv : n + 1 ∉ V)
    (hw : U ++ (n + 1) :: (V ++ (n + 1) :: W) ∈ nonnesting132213Words (n + 1))
    (he : A ++ B ++ C = U ++ (n + 1) :: (V ++ (n + 1) :: W))
    (hg : GapOrder A B C) : GapChoice (n + 1) U V W A B C := by
  have hp : A ++ B ++ C ∈ nonnesting132213Words (n + 1) := he.symm ▸ hw
  by_cases hb : B = []
  · subst B
    simp only [List.append_nil] at he hp
    by_cases ha : A = []
    · subst A
      exact Or.inl ⟨rfl, rfl, he⟩
    · obtain ⟨T, ht, rfl⟩ := left_ends_max_pair hg ha
        (word_count hp (x := n + 1) ⟨by omega, le_rfl⟩)
        (fun _ hx => (word_mem_bounds hp hx).2)
      have he' : T ++ (n + 1) :: ((n + 1) :: C) =
          U ++ (n + 1) :: (V ++ (n + 1) :: W) := by
        rw [List.append_assoc] at he
        exact he
      obtain ⟨rfl, htail⟩ := first_split ht hu he'
      obtain ⟨hV, hWC⟩ := first_split (A := []) (by simp) hv htail
      exact Or.inr (Or.inl ⟨hV.symm, rfl, rfl, hWC⟩)
  · have hm : n + 1 ∈ A ++ B ++ C := List.count_pos_iff.mp (by
      rw [word_count hp (x := n + 1) ⟨by omega, le_rfl⟩]
      decide)
    obtain ⟨rfl, hA | hA⟩ := middle_singleton hg hb
      (fun _ hx => word_count hp (word_mem_bounds hp hx))
      (fun _ hx => (word_mem_bounds hp hx).2) hm
    · subst A
      obtain ⟨hU, hC⟩ := first_split (A := []) (by simp) hu he
      exact Or.inr (Or.inr (Or.inl ⟨hU.symm, rfl, rfl, hC⟩))
    · subst A
      obtain ⟨hU, hh⟩ := first_split (A := []) (by simp) hu he
      obtain ⟨hV, hC⟩ := first_split (A := []) (by simp) hv hh
      exact Or.inr (Or.inr (Or.inr ⟨hU.symm, hV.symm, rfl, rfl, hC⟩))

private theorem prepend_max_order (C : List ℕ) : GapOrder [] [] C := by
  constructor <;> simp

private theorem order_of_gap_choice {m : ℕ} {U V W A B C : List ℕ}
    (hu : ∀ x ∈ U, x < m) (hv : ∀ x ∈ V, x < m) (hw : ∀ x ∈ W, x < m)
    (hold : GapOrder U V W) (hc : GapChoice m U V W A B C) : GapOrder A B C := by
  rcases hc with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩
  · subst A B C
    exact prepend_max_order _
  · subst V A B C
    have hinc : U.Pairwise (· ≤ ·) := by simpa using hold.increasing
    have hge : ∀ x ∈ U ++ [m, m], ∀ y ∈ W, y ≤ x := by
      intro x hx y hy
      rcases List.mem_append.mp hx with hx | hx
      · exact hold.second_ge x (List.mem_append_left _ hx) y hy
      · have he : x = m := by simpa using hx
        exact he.symm ▸ (hw y hy).le
    refine ⟨?_, ?_, ?_, ?_, by simp⟩
    · simp only [List.append_nil]
      refine List.pairwise_append.2 ⟨hinc, by simp, ?_⟩
      intro x hx y hy
      have he : y = m := by simpa using hy
      exact he.symm ▸ (hu x hx).le
    · simpa using hge
    · simpa using hge
    · intro x hx hW
      rcases List.mem_append.mp hx with hx | hx
      · exact hold.disjoint x hx hW
      · have he : x = m := by simpa using hx
        exact (Nat.ne_of_lt (hw x hW)) he
  · subst U A B C
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    intro x hx y hy
    have hxm : x = m := by simpa using hx
    subst x
    rcases List.mem_append.mp hy with hy | hy
    · exact (hv y hy).le
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hw y hy).le
  · subst U V A B C
    refine ⟨by simp, ?_, ?_, ?_, by simp⟩
    · intro x hx y hy
      have hxm : x = m := by simpa using hx
      subst x
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hw y hy).le
    · intro x hx y hy
      have hxm : x = m := by simpa using hx
      exact hxm.symm ▸ (hw y hy).le
    · intro x hx hx'
      exact (Nat.ne_of_lt (hw x hx')) (by simpa using hx)


private def restrict (w : List ℕ) (m : ℕ) : List ℕ := w.filter fun i => i ≤ m

private def rawGaps (w : List ℕ) (m : ℕ) : Bool × Bool :=
  (w.head? != some m, (w.dropWhile (· != m))[1]? != some m)

private theorem raw_gaps_form {M : ℕ} {A B C : List ℕ} (ha : M ∉ A) (hb : M ∉ B) :
    rawGaps (A ++ M :: (B ++ M :: C)) M = (!A.isEmpty, !B.isEmpty) := by
  have hd : ∀ L : List ℕ, M ∉ L →
      (L ++ M :: (B ++ M :: C)).dropWhile (· != M) = M :: (B ++ M :: C) := by
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hxm : x ≠ M := fun he => hL (by simp [he])
      simpa [List.dropWhile_cons, hxm] using ih (fun hx => hL (List.mem_cons_of_mem _ hx))
  rw [rawGaps, hd A ha]
  congr 1
  · cases A with
    | nil => simp
    | cons a as =>
      have ha' : a ≠ M := fun he => ha (by simp [he])
      simp [ha']
  · cases B with
    | nil => simp
    | cons b bs =>
      have hb' : b ≠ M := fun he => hb (by simp [he])
      simp [hb']

private theorem restrict_form {n : ℕ} {A B C : List ℕ}
    (ha : ∀ x ∈ A, x ≤ n) (hb : ∀ x ∈ B, x ≤ n) (hc : ∀ x ∈ C, x ≤ n) :
    restrict (A ++ (n + 1) :: (B ++ (n + 1) :: C)) n = A ++ B ++ C := by
  have hBC : ∀ x ∈ B ++ (n + 1) :: C, x ≤ n + 1 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (hb x hx).trans (Nat.le_succ _)
    · exact le_rfl
    · exact (hc x hx).trans (Nat.le_succ _)
  simp [restrict, List.filter_eq_self.2 (fun x hx => decide_eq_true (ha x hx)),
    filter_split hb hc, List.append_assoc]

private theorem restrict_self {n : ℕ} {w : List ℕ} (hw : w ∈ nonnesting132213Words n) :
    restrict w n = w :=
  List.filter_eq_self.2 (fun _ hx => decide_eq_true (word_mem_bounds hw hx).2)

private theorem restrict_restrict {w : List ℕ} {m n : ℕ} (hm : m ≤ n) :
    restrict (restrict w n) m = restrict w m := by
  rw [restrict, restrict, restrict, List.filter_filter]
  congr 1
  funext x
  by_cases h : x ≤ m
  · simp [h, h.trans hm]
  · simp [h]

private def Extends (m : ℕ) (u : List ℕ) (p q : Bool) (w : List ℕ) : Prop :=
  w ∈ nonnesting132213Words (m + 1) ∧ restrict w m = u ∧ rawGaps w (m + 1) = (p, q)

private theorem gap_choice_unique {m : ℕ} {U V W A B C A' B' C' : List ℕ}
    (h : GapChoice m U V W A B C) (h' : GapChoice m U V W A' B' C')
    (hp : A.isEmpty = A'.isEmpty) (hq : B.isEmpty = B'.isEmpty) :
    A = A' ∧ B = B' ∧ C = C' := by
  rcases h with ⟨hA, hB, hC⟩ | ⟨_, hA, hB, hC⟩ |
    ⟨_, hA, hB, hC⟩ | ⟨_, _, hA, hB, hC⟩ <;>
    rcases h' with ⟨hA', hB', hC'⟩ | ⟨_, hA', hB', hC'⟩ |
      ⟨_, hA', hB', hC'⟩ | ⟨_, _, hA', hB', hC'⟩ <;>
    simp_all

private def Compatible (old next : Bool × Bool) : Prop :=
  (next.1 = true → old.2 = false) ∧ (next.2 = true → old.1 = false)

private theorem extensions {n : ℕ} {u : List ℕ} (hu : u ∈ nonnesting132213Words (n + 1))
    (p q : Bool) :
    ((∃ w, Extends (n + 1) u p q w) → Compatible (rawGaps u (n + 1)) (p, q)) ∧
      (Compatible (rawGaps u (n + 1)) (p, q) → ∃! w, Extends (n + 1) u p q w) := by
  obtain ⟨U, V, W, hU, hV, hW, rfl⟩ := word_split hu
  have hU' : n + 1 ∉ U := fun h => by have := hU _ h; omega
  have hV' : n + 1 ∉ V := fun h => by have := hV _ h; omega
  rw [raw_gaps_form hU' hV']
  simp only [Compatible, Bool.not_eq_false']
  have hold := (closes_under_insertion hU hV hW).mp hu |>.2
  have inspect : ∀ w, Extends (n + 1) (U ++ (n + 1) :: (V ++ (n + 1) :: W)) p q w →
      ∃ A B C, w = A ++ (n + 1 + 1) :: (B ++ (n + 1 + 1) :: C) ∧
        GapChoice (n + 1) U V W A B C ∧ (!A.isEmpty, !B.isEmpty) = (p, q) := by
    rintro w ⟨hw, herase, hraw⟩
    obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := word_split hw
    rw [restrict_form hA hB hC] at herase
    rw [raw_gaps_form (fun h => by have := hA _ h; omega)
      (fun h => by have := hB _ h; omega)] at hraw
    exact ⟨A, B, C, rfl, gap_choice_of_order hU' hV' hu herase
      ((closes_under_insertion hA hB hC).mp hw).2, hraw⟩
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨A, B, C, _, hchoice, hraw⟩ := inspect w hw
    rcases hchoice with ⟨hA, hB, _⟩ | ⟨hV0, hA, hB, _⟩ |
      ⟨hU0, hA, hB, _⟩ | ⟨hU0, hV0, hA, hB, _⟩ <;>
      simp_all
  · intro ha
    have build : ∀ A B C,
        GapChoice (n + 1) U V W A B C → (!A.isEmpty, !B.isEmpty) = (p, q) →
        ∃! w, Extends (n + 1) (U ++ (n + 1) :: (V ++ (n + 1) :: W)) p q w := by
      intro A B C hchoice hraw
      have he : A ++ B ++ C = U ++ (n + 1) :: (V ++ (n + 1) :: W) := by
        rcases hchoice with ⟨hA, hB, hC⟩ | ⟨hV0, hA, hB, hC⟩ |
          ⟨hU0, hA, hB, hC⟩ | ⟨hU0, hV0, hA, hB, hC⟩ <;>
          simp [*, List.append_assoc]
      have hbound : ∀ x ∈ A ++ B ++ C, x ≤ n + 1 := by
        rw [he]
        exact fun _ hx => (word_mem_bounds hu hx).2
      have hA : ∀ x ∈ A, x ≤ n + 1 := fun _ hx =>
        hbound _ (List.mem_append_left _ (List.mem_append_left _ hx))
      have hB : ∀ x ∈ B, x ≤ n + 1 := fun _ hx =>
        hbound _ (List.mem_append_left _ (List.mem_append_right _ hx))
      have hC : ∀ x ∈ C, x ≤ n + 1 := fun _ hx =>
        hbound _ (List.mem_append_right _ hx)
      refine ⟨A ++ (n + 1 + 1) :: (B ++ (n + 1 + 1) :: C), ⟨?_, ?_, ?_⟩, ?_⟩
      · apply (closes_under_insertion hA hB hC).2
        exact ⟨he.symm ▸ hu, order_of_gap_choice
          (fun x hx => Nat.lt_succ_of_le (hU x hx))
          (fun x hx => Nat.lt_succ_of_le (hV x hx))
          (fun x hx => Nat.lt_succ_of_le (hW x hx)) hold hchoice⟩
      · rwa [restrict_form hA hB hC]
      · rwa [raw_gaps_form (fun h => by have := hA _ h; omega)
          (fun h => by have := hB _ h; omega)]
      · intro w hw
        obtain ⟨A', B', C', rfl, hc', hr'⟩ := inspect w hw
        rw [← hraw, Prod.mk.injEq] at hr'
        have hp : A'.isEmpty = A.isEmpty := by simpa using congrArg Bool.not hr'.1
        have hq : B'.isEmpty = B.isEmpty := by simpa using congrArg Bool.not hr'.2
        obtain ⟨rfl, rfl, rfl⟩ := gap_choice_unique hc' hchoice hp hq
        rfl
    cases p <;> cases q
    · exact build [] [] _ (Or.inl ⟨rfl, rfl, rfl⟩) rfl
    · have hU0 : U = [] := List.isEmpty_iff.mp (ha.2 rfl)
      exact build [] [n + 1] _ (Or.inr (Or.inr (Or.inl ⟨hU0, rfl, rfl, rfl⟩))) rfl
    · have hV0 : V = [] := List.isEmpty_iff.mp (ha.1 rfl)
      exact build (U ++ [n + 1, n + 1]) [] _ (Or.inr (Or.inl ⟨hV0, rfl, rfl, rfl⟩))
        (by simp)
    · have hU0 : U = [] := List.isEmpty_iff.mp (ha.2 rfl)
      have hV0 : V = [] := List.isEmpty_iff.mp (ha.1 rfl)
      exact build [n + 1] [n + 1] _ (Or.inr (Or.inr (Or.inr ⟨hU0, hV0, rfl, rfl, rfl⟩))) rfl


private def turn (m : ℕ) (p : Bool × Bool) : Bool × Bool :=
  if m % 2 = 0 then p else p.swap

private theorem turn_involutive (m : ℕ) (p : Bool × Bool) : turn m (turn m p) = p := by
  simp [turn]
  split <;> simp

/-- Swapping the gap bits on alternate letters turns the crossed conditions into
independent conditions on consecutive positions of each track. -/
private theorem turn_compatible (m : ℕ) (old next : Bool × Bool) :
    ((next.1 = true → old.2 = false) ∧ (next.2 = true → old.1 = false)) ↔
    (((turn (m + 1) next).1 = true → (turn m old).1 = false) ∧
      ((turn (m + 1) next).2 = true → (turn m old).2 = false)) := by
  have hparity : (m + 1) % 2 = 0 ↔ ¬ m % 2 = 0 := by omega
  by_cases h : m % 2 = 0
  · simp [turn, hparity, h, and_comm]
  · simp [turn, hparity, h]

private theorem step_eq (w : List ℕ) (m : ℕ) :
    nonnestingFibonacciStep w m = turn m (rawGaps (restrict w m) m) := by
  unfold nonnestingFibonacciStep turn rawGaps restrict
  split <;> rfl

private theorem map_concat (w : List ℕ) (m : ℕ) :
    nonnestingFibonacciMap (m + 1) w =
      ((nonnestingFibonacciMap m w).1 ++ [(nonnestingFibonacciStep w (m + 1)).1],
       (nonnestingFibonacciMap m w).2 ++ [(nonnestingFibonacciStep w (m + 1)).2]) := by
  simp [nonnestingFibonacciMap, List.range'_concat, List.unzip_eq_map, Nat.add_comm]

private theorem map_restrict (w : List ℕ) (m : ℕ) :
    nonnestingFibonacciMap m w = nonnestingFibonacciMap m (restrict w m) := by
  unfold nonnestingFibonacciMap
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' : j ≤ m := by
    rw [List.mem_range'_1] at hj
    omega
  simp only [step_eq, restrict_restrict hj']

private theorem last_track {m : ℕ} {w : List ℕ}
    (hw : w ∈ nonnesting132213Words (m + 1)) :
    ((nonnestingFibonacciMap (m + 1) w).1.getLast?,
     (nonnestingFibonacciMap (m + 1) w).2.getLast?) =
      (some (turn (m + 1) (rawGaps w (m + 1))).1,
       some (turn (m + 1) (rawGaps w (m + 1))).2) := by
  simp [map_concat, step_eq, restrict_self hw]

private theorem join_last {α : Type} {l : List α} (h : l ≠ []) :
    ∃ u a, l = u ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_concat_getLast h).symm⟩

private theorem infix_pair_snoc (xs : List Bool) (b : Bool) :
    [true, true] <:+: xs ++ [b] ↔
      [true, true] <:+: xs ∨ (xs.getLast? = some true ∧ b = true) := by
  rw [List.infix_append_iff_ne_nil]
  constructor
  · rintro (h | h | ⟨l, r, hl, hr, he, hls, hrp⟩)
    · exact Or.inl h
    · have := h.length_le
      simp at this
    · have hrle := hrp.length_le
      obtain ⟨rk, rs, rfl⟩ := List.exists_cons_of_ne_nil hr
      have hrs : rs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons, List.length_nil] at hrle; omega)
      subst rs
      have heq := congrArg (fun l : List Bool => l.getLast?) he
      have hrk : rk = true := by simpa using heq.symm
      subst rk
      obtain ⟨lk, ls, rfl⟩ := List.exists_cons_of_ne_nil hl
      have hls0 : ls = [] := by
        apply List.length_eq_zero_iff.mp
        have hlens := congrArg List.length he
        simp only [List.length_append, List.length_cons, List.length_nil] at hlens
        omega
      subst ls
      have hlk : lk = true := by simpa using he
      subst lk
      obtain ⟨us, hs⟩ := List.suffix_iff_exists_eq_append.mp hls
      have hb : b = true := by
        have hsub := hrp.sublist
        simpa using hsub
      exact Or.inr ⟨by simp [hs], hb⟩
  · rintro (h | ⟨h, rfl⟩)
    · exact Or.inl h
    · right
      right
      have hne : xs ≠ [] := by rintro rfl; cases h
      obtain ⟨u, a, rfl⟩ := join_last hne
      have ha : a = true := by simpa using h
      subst a
      exact ⟨[true], [true], by simp, by simp, rfl, ⟨u, rfl⟩,
        ⟨[], by simp⟩⟩

private theorem endpoint_concat (m : ℕ) (xs : List Bool) (b : Bool) :
    xs ++ [b] ∈ fibonacciEndpointWords (m + 1 + 1) ↔
      xs ∈ fibonacciEndpointWords (m + 1) ∧
      (b = true → xs.getLast? = some false) := by
  cases xs with
  | nil => simp [fibonacciEndpointWords]
  | cons x xs =>
    change ((x :: xs) ++ [b]).length = m + 1 + 1 ∧
      ((x :: xs) ++ [b]).head? ≠ some true ∧ ¬ [true, true] <:+: (x :: xs) ++ [b] ↔
        ((x :: xs).length = m + 1 ∧ (x :: xs).head? ≠ some true ∧
          ¬ [true, true] <:+: x :: xs) ∧
        (b = true → (x :: xs).getLast? = some false)
    have hlast : (x :: xs).getLast? ≠ some true ↔ (x :: xs).getLast? = some false := by
      obtain ⟨u, a, he⟩ := join_last (show x :: xs ≠ [] by simp)
      rw [he]
      cases a <;> simp
    have hh : ((x :: xs) ++ [b]).head? = (x :: xs).head? := rfl
    simp only [hh, List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
      infix_pair_snoc, not_or]
    constructor
    · rintro ⟨hlen, hhead, hinfix, hadj⟩
      exact ⟨⟨hlen, hhead, hinfix⟩, fun hb => hlast.mp (fun ht => hadj ⟨ht, hb⟩)⟩
    · rintro ⟨⟨hlen, hhead, hinfix⟩, hadj⟩
      exact ⟨hlen, hhead, hinfix, fun ⟨ht, hb⟩ => hlast.mpr (hadj hb) ht⟩


private theorem restrict_valid {m : ℕ} {w : List ℕ}
    (hw : w ∈ nonnesting132213Words (m + 1)) :
    restrict w m ∈ nonnesting132213Words m := by
  obtain ⟨A, B, C, ha, hb, hc, rfl⟩ := word_split hw
  rw [restrict_form ha hb hc]
  exact ((closes_under_insertion ha hb hc).mp hw).1

private def snocTracks (tracks : List Bool × List Bool) (bits : Bool × Bool) :
    List Bool × List Bool :=
  (tracks.1 ++ [bits.1], tracks.2 ++ [bits.2])

private theorem snoc_tracks_inj {x y : List Bool × List Bool} {a b : Bool × Bool}
    (h : snocTracks x a = snocTracks y b) : x = y ∧ a = b := by
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simpa [snocTracks] using congrArg List.dropLast hfirst
  · simpa [snocTracks] using congrArg List.dropLast hsecond
  · simpa [snocTracks] using congrArg List.getLast? hfirst
  · simpa [snocTracks] using congrArg List.getLast? hsecond

private theorem map_snoc {m : ℕ} {w : List ℕ}
    (hw : w ∈ nonnesting132213Words (m + 1)) :
    nonnestingFibonacciMap (m + 1) w =
      snocTracks (nonnestingFibonacciMap m (restrict w m)) (turn (m + 1) (rawGaps w (m + 1))) := by
  rw [map_concat, step_eq, restrict_self hw, map_restrict w m]
  rfl

private def EndsCorrectly (tracks : List Bool × List Bool) (bits : Bool × Bool) : Prop :=
  (bits.1 = true → tracks.1.getLast? = some false) ∧
  (bits.2 = true → tracks.2.getLast? = some false)

private def TrackExtension (m : ℕ) (u : List ℕ) (b : Bool × Bool) (w : List ℕ) : Prop :=
  w ∈ nonnesting132213Words (m + 1) ∧ restrict w m = u ∧
    turn (m + 1) (rawGaps w (m + 1)) = b

private theorem track_extensions {n : ℕ} {u : List ℕ}
    (hu : u ∈ nonnesting132213Words (n + 1)) (b : Bool × Bool) :
    ((∃ w, TrackExtension (n + 1) u b w) → EndsCorrectly (nonnestingFibonacciMap (n + 1) u) b) ∧
      (EndsCorrectly (nonnestingFibonacciMap (n + 1) u) b → ∃! w, TrackExtension (n + 1) u b w) := by
  let c := turn (n + 1 + 1) b
  have hturn : turn (n + 1 + 1) c = b := turn_involutive _ _
  have hf : ∀ w, Extends (n + 1) u c.1 c.2 w ↔ TrackExtension (n + 1) u b w := by
    intro w
    simp only [Extends, TrackExtension, Prod.eta]
    constructor
    · rintro ⟨hw, hu', hb⟩
      exact ⟨hw, hu', by rw [hb, hturn]⟩
    · rintro ⟨hw, hu', hb⟩
      refine ⟨hw, hu', ?_⟩
      dsimp only [c]
      rw [← hb, turn_involutive]
  have hbits : Compatible (rawGaps u (n + 1)) (c.1, c.2) ↔
      EndsCorrectly (nonnestingFibonacciMap (n + 1) u) b := by
    change Compatible (rawGaps u (n + 1)) c ↔ _
    rw [Compatible, turn_compatible (n + 1) (rawGaps u (n + 1)) c, hturn, EndsCorrectly]
    have hlast := last_track hu
    rw [Prod.mk.injEq] at hlast
    rw [hlast.1, hlast.2]
    simp
  simp_rw [← hf, ← hbits]
  exact extensions hu c.1 c.2

private theorem word_zero : nonnesting132213Words 0 = {[]} := by
  ext w
  constructor
  · intro hw
    exact List.Perm.eq_nil hw.1
  · rintro rfl
    simp [nonnesting132213Words]

private theorem word_one : nonnesting132213Words 1 = {[1, 1]} := by
  ext w
  constructor
  · intro hw
    obtain ⟨A, B, C, ha, hb, hc, rfl⟩ := word_split hw
    have he := ((closes_under_insertion ha hb hc).mp hw).1
    rw [word_zero] at he
    change A ++ B ++ C = [] at he
    obtain ⟨hab, rfl⟩ := List.append_eq_nil_iff.mp he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hab
    rfl
  · rintro rfl
    apply (closes_under_insertion (A := []) (B := []) (C := []) (n := 0)
      (by simp) (by simp) (by simp)).mpr
    exact ⟨by simp [word_zero], prepend_max_order _⟩

private theorem endpoints_zero : fibonacciEndpointWords 0 = {[]} := by
  ext w
  cases w <;> simp [fibonacciEndpointWords]

private theorem endpoints_one : fibonacciEndpointWords 1 = {[false]} := by
  ext w
  cases w with
  | nil => simp [fibonacciEndpointWords]
  | cons b bs =>
    cases bs with
    | nil =>
      have hinfix : ¬ [true, true] <:+: [b] := fun h => by simpa using h.length_le
      cases b <;> simp [fibonacciEndpointWords, hinfix]
    | cons x xs => simp [fibonacciEndpointWords]

theorem map_bijective (n : ℕ) :
    Set.BijOn (nonnestingFibonacciMap n) (nonnesting132213Words n)
      (fibonacciEndpointWords n ×ˢ fibonacciEndpointWords n) := by
  cases n with
  | zero =>
    rw [word_zero, endpoints_zero, Set.singleton_prod_singleton]
    exact Set.bijOn_singleton.mpr (by decide)
  | succ n =>
    induction n with
    | zero =>
      rw [word_one, endpoints_one, Set.singleton_prod_singleton]
      exact Set.bijOn_singleton.mpr (by decide)
    | succ n ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        let u := restrict w (n + 1)
        let b := turn (n + 1 + 1) (rawGaps w (n + 1 + 1))
        have hu : u ∈ nonnesting132213Words (n + 1) := restrict_valid hw
        have hout := ih.mapsTo hu
        have hbits := (track_extensions hu b).1 ⟨w, hw, rfl, rfl⟩
        rw [map_snoc hw]
        exact ⟨(endpoint_concat _ _ _).mpr ⟨hout.1, hbits.1⟩,
          (endpoint_concat _ _ _).mpr ⟨hout.2, hbits.2⟩⟩
      · intro w hw v hv he
        rw [map_snoc hw, map_snoc hv] at he
        obtain ⟨hpre, hbits⟩ := snoc_tracks_inj he
        have hparent := ih.injOn (restrict_valid hw) (restrict_valid hv) hpre
        let b := turn (n + 1 + 1) (rawGaps w (n + 1 + 1))
        have hext := track_extensions (restrict_valid hw) b
        obtain ⟨t, _, ht⟩ := hext.2 (hext.1 ⟨w, hw, rfl, rfl⟩)
        exact (ht w ⟨hw, rfl, rfl⟩).trans (ht v ⟨hv, hparent.symm, hbits.symm⟩).symm
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hxn : x ≠ [] := by
          rintro rfl
          have h := hx.1
          simp at h
        have hyn : y ≠ [] := by
          rintro rfl
          have h := hy.1
          simp at h
        obtain ⟨xs, a, rfl⟩ := join_last hxn
        obtain ⟨ys, b, rfl⟩ := join_last hyn
        obtain ⟨hxs, ha⟩ := (endpoint_concat n xs a).mp hx
        obtain ⟨hys, hb⟩ := (endpoint_concat n ys b).mp hy
        obtain ⟨u, hu, hmap⟩ := ih.surjOn (show (xs, ys) ∈
          fibonacciEndpointWords (n + 1) ×ˢ fibonacciEndpointWords (n + 1) from ⟨hxs, hys⟩)
        obtain ⟨w, ⟨hw, herase, hb'⟩, _⟩ := (track_extensions hu (a, b)).2 (by
          unfold EndsCorrectly
          rw [hmap]
          exact ⟨ha, hb⟩)
        exact ⟨w, hw, by rw [map_snoc hw, herase, hmap, hb']; rfl⟩

end NonnestingFibonacci
