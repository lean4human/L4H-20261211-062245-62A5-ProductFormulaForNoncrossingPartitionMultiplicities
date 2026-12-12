import Target

open Finset

-- A label x represents a vertex at depth x / 2. The height just before
-- that vertex is (x + 1) / 2, accounting for a possible incoming arc.
def wpGap (p q : ℕ) : Prop := p ≤ q ∧ q ≤ p + 1

def wpWalk (p : ℕ) : List ℕ → ℕ → Prop
  | [], q => wpGap p q
  | x :: t, q => wpGap p ((x + 1) / 2) ∧ wpWalk (x / 2) t q

def wpWord : List ℕ → ℕ → Prop
  | [], q => q = 0
  | x :: t, q => (x + 1) / 2 = 0 ∧ wpWalk (x / 2) t q

theorem wpWalk_last (p x q : ℕ) (l : List ℕ) :
    wpWalk p (l ++ [x]) q ↔ wpWalk p l ((x + 1) / 2) ∧ wpGap (x / 2) q := by
  induction l generalizing p with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, wpWalk, ih, and_assoc]

theorem wpWord_last (x q : ℕ) (l : List ℕ) :
    wpWord (l ++ [x]) q ↔ wpWord l ((x + 1) / 2) ∧ wpGap (x / 2) q := by
  cases l with
  | nil => rfl
  | cons a t => simp only [List.cons_append, wpWord, wpWalk_last, and_assoc]

def wpStrip : List ℕ → List ℕ
  | [] => []
  | 0 :: t => wpStrip t
  | (x+1) :: t => x :: wpStrip t

theorem wpStrip_word (l : List ℕ) (p : ℕ) (h : wpWalk p l 0) :
    wpWord (wpStrip l).reverse p := by
  induction l generalizing p with
  | nil =>
    change wpGap p 0 at h
    exact Nat.eq_zero_of_le_zero h.1
  | cons x t ih =>
    rw [wpWalk] at h
    cases x with
    | zero =>
      have hp : p = 0 := Nat.eq_zero_of_le_zero h.1.1
      subst p
      exact ih _ h.2
    | succ x =>
      rw [wpStrip, List.reverse_cons, wpWord_last]
      refine ⟨ih _ h.2, ?_⟩
      unfold wpGap at *
      omega

theorem wpStrip_count (l : List ℕ) (j : ℕ) :
    (wpStrip l).count j = l.count (j+1) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases x <;> simp [wpStrip, List.count_cons, ih]

theorem wpStrip_length (l : List ℕ) :
    (wpStrip l).length + l.count 0 = l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases x <;> simp [wpStrip] <;> omega

def wpSize (P : List ℕ → Prop) (m : ℕ) :=
  ∃ S : Finset (List ℕ), (∀ l, l ∈ S ↔ P l) ∧ S.card = m

theorem wpSize.congr {P Q : List ℕ → Prop} {m : ℕ} (h : wpSize P m)
    (e : ∀ l, P l ↔ Q l) : wpSize Q m := by
  obtain ⟨S, hs, hm⟩ := h
  exact ⟨S, fun l => (hs l).trans (e l), hm⟩

theorem wpSize.push {P : List ℕ → Prop} {m : ℕ} (h : wpSize P m) (x : ℕ) :
    wpSize (fun l => ∃ t, P t ∧ x :: t = l) m := by
  obtain ⟨S, hs, hm⟩ := h
  refine ⟨S.image (List.cons x), ?_, ?_⟩
  · intro l
    simp only [mem_image, hs]
  · rw [card_image_of_injective _ (by intro a b h; simpa using h), hm]

theorem wpSize.plus {P Q : List ℕ → Prop} {m k : ℕ}
    (h : wpSize P m) (g : wpSize Q k) (hd : ∀ l, P l → Q l → False) :
    wpSize (fun l => P l ∨ Q l) (m+k) := by
  obtain ⟨S, hs, hm⟩ := h
  obtain ⟨T, ht, hk⟩ := g
  refine ⟨S ∪ T, fun l => by simp [hs, ht], ?_⟩
  rw [card_union_of_disjoint, hm, hk]
  exact disjoint_left.mpr fun {l} a b => hd l ((hs l).mp a) ((ht l).mp b)

theorem wpSize.fibers {P Q : List ℕ → Prop} {m k : ℕ} (h : wpSize P m)
    (f : List ℕ → List ℕ) (hf : ∀ l, Q l → P (f l))
    (g : ∀ s, P s → wpSize (fun l => Q l ∧ f l = s) k) :
    wpSize Q (m*k) := by
  classical
  obtain ⟨S, hs, hm⟩ := h
  choose! T ht hk using g
  refine ⟨S.biUnion T, ?_, ?_⟩
  · intro l
    rw [mem_biUnion]
    constructor
    · rintro ⟨s, hmem, hl⟩
      exact ((ht s ((hs s).mp hmem) l).mp hl).1
    · intro hl
      exact ⟨f l, (hs _).mpr (hf l hl), (ht _ (hf l hl) l).mpr ⟨hl, rfl⟩⟩
  · rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ => k) (fun s hmem => hk s ((hs s).mp hmem))]
      simp [hm]
    · intro a ha b hb hab
      refine disjoint_left.mpr fun {l} hl hl' => hab ?_
      exact ((ht a ((hs _).mp ha) l).mp hl).2.symm.trans ((ht b ((hs _).mp hb) l).mp hl').2

def wpInsert (p m : ℕ) (s l : List ℕ) :=
  wpWalk p l 0 ∧ wpStrip l = s ∧ l.count 0 = m

theorem wpInsert_nil (m : ℕ) :
    wpSize (wpInsert 0 m []) 1 := by
  refine ⟨{List.replicate m 0}, ?_, card_singleton _⟩
  intro l
  rw [mem_singleton]
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => simp [wpInsert, wpWalk, wpGap, wpStrip]
    | cons x t => cases x <;> simp [wpInsert, wpStrip]
  | succ m ih =>
    cases l with
    | nil => simp [wpInsert]
    | cons x t =>
      cases x with
      | zero =>
        simp only [List.replicate_succ, List.cons.injEq, true_and, ih]
        simp [wpInsert, wpWalk, wpGap, wpStrip]
      | succ x => simp [List.replicate_succ, wpInsert, wpStrip]

theorem wpInsert_cons (p m x : ℕ) (s : List ℕ) (hg : wpGap (x / 2) p) (l : List ℕ) :
    wpInsert p m (x :: s) l ↔
      (∃ t, wpInsert ((x+1)/2) m s t ∧ (x+1) :: t = l) ∨
      (p = 0 ∧ 0 < m ∧ ∃ t, wpInsert 0 (m-1) (x :: s) t ∧ 0 :: t = l) := by
  have h : wpGap p ((x+1+1)/2) := by unfold wpGap at *; omega
  cases l with
  | nil => simp [wpInsert, wpStrip]
  | cons y l =>
    cases y with
    | zero =>
      simp [wpInsert, wpStrip, wpWalk, wpGap]
      grind
    | succ y =>
      by_cases e : y = x
      · subst y
        simp [wpInsert, wpStrip, wpWalk, h]
      · simp [wpInsert, wpStrip, e, Ne.symm e]

theorem wpWord_zero {l : List ℕ} {p : ℕ} (h : wpWord l p) (hne : l ≠ []) :
    0 < l.count 0 := by
  cases l with
  | nil => contradiction
  | cons x t =>
    rw [wpWord] at h
    have hx : x = 0 := by omega
    simp [hx]

theorem wpInsert_size (s : List ℕ) (p m : ℕ) (hs : wpWord s.reverse p) :
    wpSize (wpInsert p m s) ((m + s.count 0 - (if p = 0 then 0 else 1)).choose m) := by
  induction s generalizing p m with
  | nil =>
    change p = 0 at hs
    subst p
    simpa using wpInsert_nil m
  | cons x s ih =>
    have hc : 0 < (x :: s).count 0 := by
      simpa only [List.count_reverse] using wpWord_zero hs (by simp)
    rw [List.reverse_cons, wpWord_last] at hs
    have hcnt : ∀ a : ℕ, a + s.count 0 - (if (x+1)/2 = 0 then 0 else 1) =
        a + ((x :: s).count 0 - 1) := by
      intro a
      cases x with
      | zero => simp
      | succ x =>
        have he : (x+1+1)/2 ≠ 0 := by omega
        simp only [he, ↓reduceIte, List.count_cons_of_ne (Nat.succ_ne_zero x)] at hc ⊢
        omega
    have hpos (a : ℕ) := (ih _ a hs.1).push (x+1)
    simp_rw [hcnt] at hpos
    by_cases hp : p = 0
    · subst p
      simp only [↓reduceIte, Nat.sub_zero]
      induction m with
      | zero =>
        have hu := hpos 0
        rw [Nat.choose_zero_right] at hu ⊢
        apply hu.congr
        intro l
        rw [wpInsert_cons _ _ _ _ hs.2]
        simp
      | succ m hm =>
        have hu := (hpos (m+1)).plus (hm.push 0) (by
          rintro _ ⟨a, _, rfl⟩ ⟨b, _, he⟩
          simp at he)
        rw [show m + 1 + (x :: s).count 0 = (m + (x :: s).count 0) + 1 by omega,
          Nat.choose_succ_succ, add_comm (Nat.choose _ _) (Nat.choose _ _)]
        rw [show m + 1 + ((x :: s).count 0 - 1) = m + (x :: s).count 0 by omega] at hu
        apply hu.congr
        intro l
        rw [wpInsert_cons _ _ _ _ hs.2]
        simp
    · rw [ite_eq_right hp, show m + (x :: s).count 0 - 1 = m + ((x :: s).count 0 - 1) by omega]
      apply (hpos m).congr
      intro l
      rw [wpInsert_cons _ _ _ _ hs.2]
      simp [hp]

def wpFreq (k l : List ℕ) : Prop := ∀ j, l.count j = k[j]?.getD 0

def wpLower (l : List ℕ) := (wpStrip l).reverse

theorem wpFreq_cons (a : ℕ) (k l : List ℕ) :
    wpFreq (a :: k) l ↔ l.count 0 = a ∧ wpFreq k (wpLower l) := by
  simp only [wpFreq, wpLower, List.count_reverse, wpStrip_count]
  exact ⟨fun h => ⟨h 0, fun j => h (j+1)⟩, fun h j => by
    cases j with
    | zero => exact h.1
    | succ i => exact h.2 i⟩

theorem wpFreq_nil (l : List ℕ) : wpFreq [] l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons x t => simpa [List.count_cons] using h x
  · rintro rfl
    simp [wpFreq]

theorem wpFreq_length {k l : List ℕ} (h : wpFreq k l) : l.length = k.sum := by
  induction k generalizing l with
  | nil => rw [(wpFreq_nil l).mp h]; rfl
  | cons a k ih =>
    rw [wpFreq_cons] at h
    have ht := ih h.2
    simp only [wpLower, List.length_reverse] at ht
    rw [List.sum_cons, ← ht, ← h.1, add_comm, wpStrip_length]

def wpGood (k l : List ℕ) := wpWord l 0 ∧ wpFreq k l

theorem wpGood_lower (m : ℕ) (k l : List ℕ) (h : wpGood ((m+1) :: k) l) :
    wpGood k (wpLower l) := by
  obtain ⟨hw,hf⟩ := h
  rw [wpFreq_cons] at hf
  refine ⟨?_, hf.2⟩
  cases l with
  | nil => simp at hf
  | cons x t =>
    rw [wpWord] at hw
    have : x = 0 := by omega
    subst x
    exact wpStrip_word t 0 hw.2

theorem wpGood_fiber (m : ℕ) (k s : List ℕ) (hs : wpGood k s) :
    wpSize (fun l => wpGood ((m+1) :: k) l ∧ wpLower l = s)
      ((m + s.count 0).choose m) := by
  have hr := (wpInsert_size s.reverse 0 m (by simpa using hs.1)).push 0
  simp only [List.count_reverse, ↓reduceIte, Nat.sub_zero] at hr
  apply hr.congr
  intro l
  constructor
  · rintro ⟨t, ⟨h,ht,hc⟩, rfl⟩
    have he : wpLower (0 :: t) = s := by simp [wpLower, wpStrip, ht]
    exact ⟨⟨⟨rfl, h⟩, (wpFreq_cons _ _ _).mpr
      ⟨by simp [hc], he.symm ▸ hs.2⟩⟩, he⟩
  · rintro ⟨⟨hw,hf⟩, he⟩
    rw [wpFreq_cons] at hf
    cases l with
    | nil => simp at hf
    | cons x t =>
      rw [wpWord] at hw
      have hx : x = 0 := by omega
      subst x
      refine ⟨t, ⟨hw.2, ?_, ?_⟩, rfl⟩
      · rw [← he]; simp [wpLower, wpStrip]
      · simpa [List.count_cons] using hf.1

theorem wpFactor (m : ℕ) (k : List ℕ) :
    MD.prodFormula ((m+1)::k) =
      MD.prodFormula k * (m + k[0]?.getD 0).choose m := by
  cases k with
  | nil => simp [MD.prodFormula]
  | cons b t =>
    have e : m + 1 + b - 1 = m + b := by omega
    simp only [MD.prodFormula, List.tail_cons, List.zip_cons_cons, List.map_cons,
      List.prod_cons, List.getElem?_cons_zero, Option.getD_some, e]
    rw [mul_comm, Nat.choose_symm_add (a := m) (b := b)]

theorem wpCount (k : List ℕ) (hk : ∀ x ∈ k, 0 < x) :
    wpSize (wpGood k) (MD.prodFormula k) ∧ 0 < MD.prodFormula k := by
  induction k with
  | nil =>
    refine ⟨⟨{[]}, ?_, rfl⟩, by simp [MD.prodFormula]⟩
    intro l
    simp only [wpGood, wpFreq_nil, mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, rfl⟩, And.right⟩
  | cons a k ih =>
    obtain ⟨ht, hp⟩ := ih (fun x hx => hk x (by simp [hx]))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk a (by simp)).ne'
    rw [wpFactor]
    refine ⟨ht.fibers wpLower (wpGood_lower m k) ?_, Nat.mul_pos hp (Nat.choose_pos (by omega))⟩
    intro s hs
    have e := wpGood_fiber m k s hs
    rw [hs.2 0] at e
    exact e

-- Local conditions including the initial and terminal heights.
def wpLegal {n : ℕ} (w : Fin n → ℕ) :=
  (∀ i : Fin n, i.val = 0 → (w i + 1) / 2 = 0) ∧
  (∀ i j : Fin n, i.val + 1 = j.val → wpGap (w i / 2) ((w j + 1) / 2)) ∧
  (∀ i : Fin n, i.val + 1 = n → w i / 2 = 0)

theorem wpWalk_iff {n : ℕ} (w : Fin n → ℕ) (p : ℕ) :
    wpWalk p (List.ofFn w) 0 ↔
    ((n = 0 → p = 0) ∧
    (∀ i : Fin n, i.val = 0 → wpGap p ((w i + 1) / 2)) ∧
    (∀ i j : Fin n, i.val + 1 = j.val → wpGap (w i / 2) ((w j + 1) / 2)) ∧
    (∀ i : Fin n, i.val + 1 = n → w i / 2 = 0)) := by
  induction n generalizing p with
  | zero => simp [wpWalk, wpGap]
  | succ n ih =>
    rw [List.ofFn_succ, wpWalk, ih]
    simp only [Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
      Nat.succ.injEq, false_implies, forall_const, true_and]
    tauto

theorem wpLegal_iff {n : ℕ} (w : Fin n → ℕ) :
    wpWord (List.ofFn w) 0 ↔ wpLegal w := by
  cases n with
  | zero => simp [wpLegal, wpWord]
  | succ n =>
    rw [List.ofFn_succ, wpWord, wpWalk_iff]
    simp only [wpLegal, Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
      Nat.succ.injEq, false_implies, forall_const, true_and]
    tauto

variable {n : ℕ}

abbrev wpPart (n : ℕ) := Finpartition (univ : Finset (Fin n))

def wpLink (w : Fin n → ℕ) (a b : Fin n) :=
  w a / 2 = w b / 2 ∧
  ∀ i : Fin n, (a < i ∧ i ≤ b) ∨ (b < i ∧ i ≤ a) → w a / 2 < (w i + 1) / 2

def wpRel (w : Fin n → ℕ) : Setoid (Fin n) where
  r := wpLink w
  iseqv := by
    constructor
    · exact fun a => ⟨rfl, by intro i h; omega⟩
    · intro a b h
      refine ⟨h.1.symm, fun i hi => ?_⟩
      rw [← h.1]
      exact h.2 i hi.symm
    · intro a b c h g
      refine ⟨h.1.trans g.1, fun i hi => ?_⟩
      by_cases he : (a < i ∧ i ≤ b) ∨ (b < i ∧ i ≤ a)
      · exact h.2 i he
      · rw [h.1]
        exact g.2 i (by omega)

open Classical in
noncomputable def wpBuild (w : Fin n → ℕ) : wpPart n :=
  Finpartition.ofSetoid (wpRel w)

theorem wpBuild_eq (w : Fin n → ℕ) (a b : Fin n) :
    (wpBuild w).part a = (wpBuild w).part b ↔ wpLink w a b := by
  rw [eq_comm, ← Finpartition.mem_part_iff_part_eq_part _ (mem_univ b) (mem_univ a)]
  classical
  unfold wpBuild
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem wpBuild_nc (w : Fin n → ℕ) : MD.IsNoncrossing (wpBuild w) := by
  let P := wpBuild w
  intro B hB C hC hne a ha c hc b hb d hd h
  have ea := P.part_eq_of_mem hB ha
  have eb := P.part_eq_of_mem hC hb
  have ac := (wpBuild_eq w a c).mp (ea.trans (P.part_eq_of_mem hB hc).symm)
  have bd := (wpBuild_eq w b d).mp (eb.trans (P.part_eq_of_mem hC hd).symm)
  apply hne
  refine ea.symm.trans (Eq.trans ((wpBuild_eq w a b).mpr ?_) eb)
  have he := ac.2 b (by omega)
  have hf := bd.2 c (by omega)
  have eg := ac.1
  exact ⟨by omega, fun i hi => ac.2 i (by omega)⟩

theorem wpArc_iff (P : wpPart n) (a b : Fin n) :
    MD.IsArc P a b ↔ a < b ∧ P.part a = P.part b ∧
      ∀ i, a < i → i < b → P.part a ≠ P.part i := by
  constructor
  · rintro ⟨h, B, hB, ha, hb, hn⟩
    have e := P.part_eq_of_mem hB ha
    refine ⟨h, e.trans (P.part_eq_of_mem hB hb).symm, ?_⟩
    intro i hi hj he
    exact hn i ((P.part_eq_iff_mem hB).mp (he.symm.trans e)) ⟨hi, hj⟩
  · rintro ⟨h, e, g⟩
    have ha := P.part_mem.mpr (mem_univ a)
    exact ⟨h, P.part a, ha, P.mem_part (mem_univ _), (P.part_eq_iff_mem ha).mp e.symm,
      fun i hi h' => g i h'.1 h'.2 (P.part_eq_of_mem ha hi).symm⟩

theorem wpBuild_arc (w : Fin n → ℕ) (a b : Fin n) :
    MD.IsArc (wpBuild w) a b ↔ a < b ∧ wpLink w a b ∧
      ∀ i, a < i → i < b → w a / 2 < w i / 2 := by
  simp only [wpArc_iff, ne_eq, wpBuild_eq]
  refine and_congr_right fun hab => and_congr_right fun h => ?_
  constructor
  · intro g i hi hj
    have := h.2 i (by omega)
    by_contra hn
    exact g i hi hj ⟨by omega, fun x hx => h.2 x (by omega)⟩
  · intro g i hi hj he
    exact (g i hi hj).ne he.1

open Classical in
noncomputable def wpActive (P : wpPart n) (i : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => MD.IsArc P ab.1 ab.2 ∧ ab.1 < i ∧ i ≤ ab.2

theorem wpAct {P : wpPart n} {i : Fin n} {ab : Fin n × Fin n} :
    ab ∈ wpActive P i ↔ MD.IsArc P ab.1 ab.2 ∧ ab.1 < i ∧ i ≤ ab.2 := by
  simp [wpActive]

theorem wpArc_unique {P : wpPart n} {a b c : Fin n} (h : MD.IsArc P a b)
    (g : MD.IsArc P a c) : b = c := by
  rw [wpArc_iff] at h g
  rcases lt_trichotomy b c with e|e|e
  · exact (g.2.2 b h.1 e h.2.1).elim
  · exact e
  · exact (h.2.2 c g.1 e g.2.1).elim

-- Find the endpoints of the active arc at level k.
theorem wpLeft {w : Fin n → ℕ} (hw : wpLegal w) (i : Fin n) (k : ℕ)
    (hk : k < (w i + 1) / 2) :
    ∃ a, a < i ∧ w a / 2 = k ∧ ∀ j, a < j → j < i → k < w j / 2 := by
  have hi : 0 < i.val := by
    by_contra! he
    have := hw.1 i (by omega)
    omega
  let z : Fin n := ⟨0, by omega⟩
  let S := univ.filter fun a : Fin n => a < i ∧ w a / 2 ≤ k
  have hz := hw.1 z rfl
  have hs : S.Nonempty := ⟨z, mem_filter.mpr
    ⟨mem_univ _, show z < i from hi, by omega⟩⟩
  let a := S.max' hs
  have ha : a < i ∧ w a / 2 ≤ k := (mem_filter.mp (S.max'_mem hs)).2
  have hm : ∀ j, a < j → j < i → k < w j / 2 := by
    intro j h g
    by_contra! e
    exact h.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _, g, e⟩))
  refine ⟨a, ha.1, ?_, hm⟩
  let b : Fin n := ⟨a.val + 1, by omega⟩
  have hb : a.val + 1 = b.val := rfl
  have hg := (hw.2.1 a b hb).2
  by_cases he : b = i
  · rw [he] at hg
    omega
  · have := hm b (by omega) (by omega)
    omega

theorem wpRight {w : Fin n → ℕ} (hw : wpLegal w) (i : Fin n) (k : ℕ)
    (hk : k < (w i + 1) / 2) :
    ∃ b, i ≤ b ∧ w b / 2 = k ∧ k < (w b + 1) / 2 ∧
      ∀ j, i ≤ j → j < b → k < w j / 2 := by
  have hn := i.isLt
  let z : Fin n := ⟨n-1, by omega⟩
  have hz : z.val + 1 = n := by dsimp [z]; omega
  have hd := hw.2.2 z hz
  let S := univ.filter fun b : Fin n => i ≤ b ∧ w b / 2 ≤ k
  have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩⟩
  let b := S.min' hs
  have hb : i ≤ b ∧ w b / 2 ≤ k := (mem_filter.mp (S.min'_mem hs)).2
  have hm : ∀ j, i ≤ j → j < b → k < w j / 2 := by
    intro j g h
    by_contra! e
    exact h.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _, g, e⟩))
  have hg : k < (w b + 1) / 2 := by
    by_cases he : b = i
    · rwa [he]
    · let a : Fin n := ⟨b.val - 1, by omega⟩
      have ha : a.val + 1 = b.val := by dsimp [a]; omega
      exact (hm a (by omega) (by omega)).trans_le (hw.2.1 a b ha).1
  exact ⟨b, hb.1, by omega, hg, hm⟩

theorem wpSurjArc {w : Fin n → ℕ} (hw : wpLegal w) (i : Fin n) (k : ℕ)
    (hk : k < (w i + 1) / 2) :
    ∃ ab ∈ wpActive (wpBuild w) i, w ab.1 / 2 = k := by
  obtain ⟨a, ha, ea, ga⟩ := wpLeft hw i k hk
  obtain ⟨b, hb, eb, h, gb⟩ := wpRight hw i k hk
  have g : ∀ j, a < j → j < b → w a / 2 < w j / 2 := by
    intro j u v
    rw [ea]
    rcases lt_or_ge j i with e|e
    · exact ga j u e
    · exact gb j e v
  refine ⟨(a,b), wpAct.mpr ⟨(wpBuild_arc w a b).mpr
    ⟨by omega, ⟨ea.trans eb.symm, ?_⟩, g⟩, ha, hb⟩, ea⟩
  intro j hj
  by_cases e : j = b
  · rwa [e, ea]
  · have := g j (by omega) (by omega)
    omega

theorem wpBuild_H {w : Fin n → ℕ} (hw : wpLegal w) (i : Fin n) :
    MD.H (wpBuild w) i = (w i + 1) / 2 := by
  change (wpActive (wpBuild w) i).card = _
  conv => rhs; rw [← card_range ((w i + 1) / 2)]
  apply card_bij (fun ab _ => w ab.1 / 2)
  · intro ab h
    obtain ⟨e,ha,hb⟩ := wpAct.mp h
    exact mem_range.mpr (((wpBuild_arc _ _ _).mp e).2.1.2 i (.inl ⟨ha,hb⟩))
  · rintro ⟨a,b⟩ h ⟨c,d⟩ g he
    obtain ⟨ea,ha,hb⟩ := wpAct.mp h
    obtain ⟨ec,hc,hd⟩ := wpAct.mp g
    change w a / 2 = w c / 2 at he
    rcases lt_trichotomy a c with e|e|e
    · exact (((wpBuild_arc _ _ _).mp ea).2.2 c e (hc.trans_le hb)).ne.elim he
    · subst c
      exact Prod.ext rfl (wpArc_unique ea ec)
    · exact (((wpBuild_arc _ _ _).mp ec).2.2 a e (ha.trans_le hd)).ne.elim he.symm
  · intro k hk
    obtain ⟨ab,h,e⟩ := wpSurjArc hw i k (mem_range.mp hk)
    exact ⟨ab,h,e⟩

def wpPred (P : wpPart n) (i : Fin n) := ∃ a, MD.IsArc P a i

open Classical in
noncomputable def wpInside (P : wpPart n) (i : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => MD.IsArc P ab.1 ab.2 ∧ ab.1 < i ∧ i < ab.2

theorem wpIn {P : wpPart n} {i : Fin n} {ab : Fin n × Fin n} :
    ab ∈ wpInside P i ↔ MD.IsArc P ab.1 ab.2 ∧ ab.1 < i ∧ i < ab.2 := by
  simp [wpInside]

theorem wpArc_inj {P : wpPart n} {a b c : Fin n} (h : MD.IsArc P a c)
    (g : MD.IsArc P b c) : a = b := by
  rw [wpArc_iff] at h g
  rcases lt_trichotomy a b with e|e|e
  · exact (h.2.2 b e g.1 (h.2.1.trans g.2.1.symm)).elim
  · exact e
  · exact (g.2.2 a e h.1 (g.2.1.trans h.2.1.symm)).elim

open Classical in
theorem wpH (P : wpPart n) (i : Fin n) :
    MD.H P i = (wpInside P i).card + if wpPred P i then 1 else 0 := by
  change (wpActive P i).card = _
  split
  · rename_i h
    obtain ⟨a, ha⟩ := h
    have e : wpActive P i = insert (a,i) (wpInside P i) := by
      ext ⟨b,c⟩
      rw [wpAct, mem_insert, wpIn]
      change MD.IsArc P b c ∧ b < i ∧ i ≤ c ↔ (b,c) = (a,i) ∨ MD.IsArc P b c ∧ b < i ∧ i < c
      constructor
      · rintro ⟨hb, u, v⟩
        rcases v.eq_or_lt with rfl|lt
        · exact Or.inl (Prod.ext (wpArc_inj hb ha) rfl)
        · exact Or.inr ⟨hb,u,lt⟩
      · rintro (he|⟨hb,u,v⟩)
        · cases he
          exact ⟨ha,ha.1,le_rfl⟩
        · exact ⟨hb,u,v.le⟩
    rw [e, card_insert_of_notMem (by simp [wpIn])]
  · rename_i h
    have e : wpActive P i = wpInside P i := by
      ext ab
      rw [wpAct, wpIn]
      exact ⟨fun ⟨g,u,v⟩ => ⟨g,u,v.lt_of_ne fun he => h ⟨ab.1, he.symm ▸ g⟩⟩,
        fun ⟨g,u,v⟩ => ⟨g,u,v.le⟩⟩
    rw [e, add_zero]

theorem wpNoCross {P : wpPart n} (hp : MD.IsNoncrossing P)
    {a b c d : Fin n} (h : MD.IsArc P a c) (g : MD.IsArc P b d)
    (u : a < b) (v : b < c) (z : c < d) : False := by
  obtain ⟨_, B, hb, ha, hc, e⟩ := h
  obtain ⟨_, C, he, hf, hd, _⟩ := g
  have hn : B ≠ C := by rintro rfl; exact e b hf ⟨u,v⟩
  exact hp B hb C he hn a ha c hc b hf d hd ⟨u,v,z⟩

theorem wpRank {P : wpPart n} (hp : MD.IsNoncrossing P) {a i : Fin n}
    (ha : MD.IsArc P a i) : MD.rank P i a = MD.H P i := by
  unfold MD.rank MD.H
  congr 1
  ext ⟨b,c⟩
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨g,h,e,_⟩ => ⟨g,h,e⟩, fun ⟨g,h,e⟩ => ⟨g,h,e,?_⟩⟩
  by_contra! hn
  rcases e.eq_or_lt with rfl|lt
  · exact hn.ne (wpArc_inj ha g)
  · exact wpNoCross hp ha g hn h lt

open Classical in
noncomputable def wpCode (P : wpPart n) (i : Fin n) : ℕ :=
  2 * (wpInside P i).card + if wpPred P i then 1 else 0

theorem wpDepth (P : wpPart n) (i : Fin n) :
    wpCode P i / 2 = (wpInside P i).card := by
  unfold wpCode
  split <;> omega

theorem wpHeight (P : wpPart n) (i : Fin n) :
    (wpCode P i + 1) / 2 = MD.H P i := by
  rw [wpH]
  unfold wpCode
  split <;> omega

theorem wpCode_legal (P : wpPart n) : wpLegal (wpCode P) := by
  constructor
  · intro i hi
    rw [wpHeight]
    change (wpActive P i).card = 0
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun ab h => by
      have := (wpAct.mp h).2.1
      omega
  constructor
  · intro i j e
    rw [wpHeight, wpDepth]
    change wpGap (wpInside P i).card (wpActive P j).card
    have he : wpInside P i ⊆ wpActive P j := by
      intro ab h
      obtain ⟨g,u,v⟩ := wpIn.mp h
      exact wpAct.mpr ⟨g,by omega,by omega⟩
    refine ⟨card_le_card he, ?_⟩
    have hf : (wpActive P j \ wpInside P i).card ≤ 1 := by
      have hg (ab) (h : ab ∈ wpActive P j \ wpInside P i) :
          MD.IsArc P ab.1 ab.2 ∧ ab.1 = i := by
        rw [mem_sdiff, wpAct, wpIn] at h
        exact ⟨h.1.1, by
          by_contra hn
          exact h.2 ⟨h.1.1, by omega, by omega⟩⟩
      refine card_le_one.mpr fun ab h cd g => ?_
      obtain ⟨ha,ea⟩ := hg ab h
      obtain ⟨hc,ec⟩ := hg cd g
      rw [ea] at ha
      rw [ec] at hc
      exact Prod.ext (ea.trans ec.symm) (wpArc_unique ha hc)
    rw [card_sdiff_of_subset he] at hf
    omega
  · intro i hi
    rw [wpDepth]
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun ab h => by
      have := (wpIn.mp h).2.2
      omega

theorem wpBuild_pred {w : Fin n → ℕ} (hw : wpLegal w) (i : Fin n) :
    wpPred (wpBuild w) i ↔ w i / 2 < (w i + 1) / 2 := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨e, ⟨g, f⟩, _⟩ := (wpBuild_arc _ _ _).mp h
    rw [← g]
    exact f i (.inl ⟨e,le_rfl⟩)
  · intro h
    obtain ⟨a,ha,ea,ga⟩ := wpLeft hw i _ h
    refine ⟨a, (wpBuild_arc _ _ _).mpr ⟨ha, ⟨ea, ?_⟩, by rw [ea]; exact ga⟩⟩
    intro j hj
    by_cases he : j = i
    · rwa [he,ea]
    · have := ga j (by omega) (by omega)
      omega

theorem wpCode_build {w : Fin n → ℕ} (hw : wpLegal w) : wpCode (wpBuild w) = w := by
  funext i
  have h := wpH (wpBuild w) i
  rw [wpBuild_H hw] at h
  unfold wpCode
  split <;> rename_i he
  · rw [ite_eq_left he] at h
    have := (wpBuild_pred hw i).mp he
    omega
  · rw [ite_eq_right he] at h
    have := mt (wpBuild_pred hw i).mpr he
    omega

theorem wpEnclose {P : wpPart n} (hp : MD.IsNoncrossing P) {a b : Fin n}
    (h : MD.IsArc P a b) : wpInside P a = wpInside P b := by
  ext ⟨c,d⟩
  rw [wpIn, wpIn]
  change MD.IsArc P c d ∧ c < a ∧ a < d ↔ MD.IsArc P c d ∧ c < b ∧ b < d
  have hab := h.1
  constructor
  · rintro ⟨g,u,v⟩
    refine ⟨g,u.trans hab,?_⟩
    rcases lt_trichotomy d b with e|e|e
    · exact (wpNoCross hp g h u v e).elim
    · subst d
      exact (u.ne (wpArc_inj g h)).elim
    · exact e
  · rintro ⟨g,u,v⟩
    refine ⟨g,?_,hab.trans v⟩
    rcases lt_trichotomy a c with e|e|e
    · exact (wpNoCross hp h g e u v).elim
    · subst c
      exact (v.ne (wpArc_unique h g)).elim
    · exact e

theorem wpDeeper {P : wpPart n} (hp : MD.IsNoncrossing P) {a b : Fin n}
    (h : MD.IsArc P a b) (i : Fin n) (u : a < i) (v : i < b) :
    (wpInside P a).card < (wpInside P i).card := by
  apply card_lt_card
  constructor
  · intro ab he
    have f := (wpIn.mp he).2.1
    rw [wpEnclose hp h] at he
    exact wpIn.mpr ⟨(wpIn.mp he).1, f.trans u, v.trans (wpIn.mp he).2.2⟩
  · intro g
    have := (wpIn.mp (g ((wpIn (ab := (a,b))).mpr ⟨h,u,v⟩))).2.1
    exact lt_irrefl a this

theorem wpPreserve {P : wpPart n} (hp : MD.IsNoncrossing P) {a b : Fin n}
    (h : MD.IsArc P a b) : MD.IsArc (wpBuild (wpCode P)) a b := by
  rw [wpBuild_arc]
  have hg : ∀ i, a < i → i < b → wpCode P a / 2 < wpCode P i / 2 := by
    intro i u v
    rw [wpDepth, wpDepth]
    exact wpDeeper hp h i u v
  refine ⟨h.1, ⟨by rw [wpDepth, wpDepth, wpEnclose hp h], ?_⟩, hg⟩
  intro i hi
  have hab := h.1
  by_cases e : i = b
  · subst i
    have hf : wpPred P b := ⟨a,h⟩
    rw [wpHeight, wpH, wpDepth, wpEnclose hp h, ite_eq_left hf]
    omega
  · have := hg i (by omega) (by omega)
    omega

theorem wpSameArcs {P : wpPart n} (hp : MD.IsNoncrossing P) (a b : Fin n) :
    MD.IsArc (wpBuild (wpCode P)) a b ↔ MD.IsArc P a b := by
  refine ⟨fun h => ?_, wpPreserve hp⟩
  have he := (wpBuild_pred (wpCode_legal P) b).mp ⟨a,h⟩
  rw [wpDepth, wpHeight, wpH] at he
  have hf : wpPred P b := by
    by_contra hn
    simp [hn] at he
  obtain ⟨c,hc⟩ := hf
  rwa [wpArc_inj h (wpPreserve hp hc)]

theorem wpPrevious (P : wpPart n) (a b : Fin n) (h : a < b) (e : P.part a = P.part b) :
    ∃ c, a ≤ c ∧ MD.IsArc P c b := by
  let S := univ.filter fun c => c < b ∧ P.part c = P.part b
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,h,e⟩
  have hs : S.Nonempty := ⟨_,ha⟩
  obtain ⟨hb,hc⟩ := (mem_filter.mp (S.max'_mem hs)).2
  refine ⟨_, S.le_max' _ ha, (wpArc_iff _ _ _).mpr ⟨hb,hc,?_⟩⟩
  intro i u v g
  exact u.not_ge (S.le_max' _ (mem_filter.mpr ⟨mem_univ _,v,g.symm.trans hc⟩))

theorem wpParts_le {P Q : wpPart n} (h : ∀ a b, MD.IsArc P a b → MD.IsArc Q a b)
    (a b : Fin n) (hab : a ≤ b) (e : P.part a = P.part b) : Q.part a = Q.part b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases hab.eq_or_lt with he|he
    · rw [he]
    obtain ⟨c,hc,g⟩ := wpPrevious P a b he e
    have ec := ((wpArc_iff _ _ _).mp g).2.1
    exact (ih c g.1 hc (e.trans ec.symm)).trans ((wpArc_iff _ _ _).mp (h _ _ g)).2.1

theorem wpParts_sub {P Q : wpPart n} (h : ∀ a b, MD.IsArc P a b ↔ MD.IsArc Q a b) :
    P.parts ⊆ Q.parts := by
  intro B hB
  obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hB
  rw [← P.part_eq_of_mem hB ha]
  suffices he : P.part a = Q.part a by rw [he]; exact Q.part_mem.mpr (mem_univ _)
  ext i
  rw [P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),
    Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
  rcases le_total i a with e|e
  · exact ⟨wpParts_le (fun x y => (h x y).mp) _ _ e,
      wpParts_le (fun x y => (h x y).mpr) _ _ e⟩
  · exact ⟨fun g => (wpParts_le (fun x y => (h x y).mp) _ _ e g.symm).symm,
      fun g => (wpParts_le (fun x y => (h x y).mpr) _ _ e g.symm).symm⟩

theorem wpBuild_code {P : wpPart n} (hp : MD.IsNoncrossing P) :
    wpBuild (wpCode P) = P :=
  Finpartition.ext (Subset.antisymm (wpParts_sub (wpSameArcs hp))
    (wpParts_sub (fun a b => (wpSameArcs hp a b).symm)))

-- The multiplicities of the labels are the coordinates in the question.
theorem wpOfFn_count (w : Fin n → ℕ) (j : ℕ) :
    (List.ofFn w).count j = (univ.filter fun i => w i = j).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, card_filter, card_filter, Fin.sum_univ_succ]
    simp [add_comm]

theorem wpG {P : wpPart n} (hp : MD.IsNoncrossing P) (j : ℕ) :
    MD.g P (j+1) = (List.ofFn (wpCode P)).count (2*j+1) := by
  rw [wpOfFn_count]
  unfold MD.g
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a,ha,he⟩
    have hf : wpPred P i := ⟨a,ha⟩
    rw [wpRank hp ha, wpH, ite_eq_left hf] at he
    rw [wpCode, ite_eq_left hf]
    omega
  · intro h
    rw [wpCode] at h
    split at h
    · rename_i hf
      obtain ⟨a,ha⟩ := hf
      refine ⟨a,ha,?_⟩
      rw [wpRank hp ha, wpH, ite_eq_left (show wpPred P i from ⟨a,ha⟩)]
      omega
    · omega

theorem wpEll_zero (P : wpPart n) :
    MD.ell P 0 = (List.ofFn (wpCode P)).count 0 := by
  rw [wpOfFn_count]
  unfold MD.ell
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ← wpHeight]
  omega

theorem wpEll (P : wpPart n) (j : ℕ) :
    MD.ell P (j+1) = (List.ofFn (wpCode P)).count (2*j+1) +
      (List.ofFn (wpCode P)).count (2*j+2) := by
  rw [wpOfFn_count, wpOfFn_count, ← card_union_of_disjoint]
  · unfold MD.ell
    congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, ← wpHeight]
    omega
  · intro S h g
    exact fun i hi => by
      have ha := (mem_filter.mp (h hi)).2
      have hb := (mem_filter.mp (g hi)).2
      omega

theorem wpProfile (f : ℕ → ℕ) (p : ℕ) :
    f 0 :: (List.range p).flatMap (fun j => [f (2*j+1), f (2*j+2)]) =
      (List.range (2*p+1)).map f := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.range_succ, List.flatMap_append, ← List.cons_append, ih,
      show 2 * (p+1) + 1 = 2*p+1+1+1 by omega,
      @List.range_succ (2*p+1+1), @List.range_succ (2*p+1)]
    simp [List.append_assoc]

def wpTrim (l : List ℕ) := if l.getLast? = some 0 then l.dropLast else l

theorem wpZ {P : wpPart n} (hp : MD.IsNoncrossing P) :
    MD.z P = wpTrim ((List.range (2 * MD.peak P + 1)).map
      (fun j => (List.ofFn (wpCode P)).count j)) := by
  unfold MD.z
  rw [← wpProfile]
  simp only [wpEll_zero, wpEll, wpG hp, Nat.add_sub_cancel_left]
  rfl

theorem wpTrim_freq (l : List ℕ) (N : ℕ) (hb : ∀ x ∈ l, x < N) :
    wpFreq (wpTrim ((List.range N).map (fun j => l.count j))) l := by
  have h (j : ℕ) : l.count j =
      (((List.range N).map (fun x => l.count x))[j]?).getD 0 := by
    by_cases hj : j < N
    · rw [List.getElem?_map, List.getElem?_range hj]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact List.count_eq_zero.mpr fun he => hj (hb j he)
  unfold wpTrim
  split
  · rename_i he
    obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp he
    rw [hs, List.dropLast_concat]
    intro j
    rw [h, hs]
    by_cases hj : j < s.length
    · rw [List.getElem?_append_left hj]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show s.length ≤ j by omega)]
      cases j - s.length <;> simp
  · exact h

theorem wpTrim_eq {l k : List ℕ} {N : ℕ} (hb : ∀ x ∈ l, x < N)
    (hm : ∃ x ∈ l, N ≤ x + 2) (hk : ∀ x ∈ k, 0 < x) (hf : wpFreq k l) :
    wpTrim ((List.range N).map (fun j => l.count j)) = k := by
  have hu : k.length ≤ N := by
    by_contra! h
    have hp := hk _ (List.getElem_mem h)
    have he := hf N
    rw [List.getElem?_eq_getElem h, Option.getD_some] at he
    have hz := List.count_eq_zero.mpr (show N ∉ l from fun hn => (lt_irrefl N) (hb N hn))
    omega
  obtain ⟨x,hx,hm⟩ := hm
  have hl : N ≤ k.length + 1 := by
    by_contra! h
    have he := hf x
    rw [List.getElem?_eq_none (by omega)] at he
    exact List.count_eq_zero.mp he hx
  have e : (List.range k.length).map (fun j => l.count j) = k := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have g := hf i
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at g
      simpa using g
  rcases hu.eq_or_lt with he|he
  · rw [← he, e]
    have hn : k.getLast? ≠ some 0 := by
      intro ht
      obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp ht
      exact lt_irrefl 0 (hk 0 (by simp [hs]))
    simp [wpTrim, hn]
  · have hz := hf k.length
    rw [List.getElem?_eq_none (le_refl _), Option.getD_none] at hz
    rw [show N = k.length + 1 by omega, List.range_succ, List.map_append, e]
    simp [wpTrim, hz]

theorem wpZ_iff {P : wpPart n} (hp : MD.IsNoncrossing P) (hn : 1 ≤ n)
    {k : List ℕ} (hk : ∀ x ∈ k, 0 < x) :
    MD.z P = k ↔ wpFreq k (List.ofFn (wpCode P)) := by
  rw [wpZ hp]
  have hb : ∀ x ∈ List.ofFn (wpCode P), x < 2 * MD.peak P + 1 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have h : MD.H P i ≤ MD.peak P := le_sup (f := MD.H P) (mem_univ _)
    rw [← wpHeight] at h
    omega
  constructor
  · rintro rfl
    exact wpTrim_freq _ _ hb
  · intro hf
    refine wpTrim_eq hb ?_ hk hf
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, mem_univ _⟩
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ hu (MD.H P)
    refine ⟨wpCode P i, List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
    rw [MD.peak, hi, ← wpHeight]
    omega

theorem wpOfFn_exists (l : List ℕ) (h : l.length = n) :
    ∃ w : Fin n → ℕ, List.ofFn w = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

theorem wpMult (hn : 1 ≤ n) (k : Composition n) (m : ℕ) (h : wpSize (wpGood k.blocks) m) :
    MD.Mult n k.blocks = m := by
  classical
  obtain ⟨S,hs,hm⟩ := h
  have hk : ∀ x ∈ k.blocks, 0 < x := fun _ hx => k.blocks_pos hx
  let A := {P : wpPart n // MD.IsNoncrossing P ∧ MD.z P = k.blocks}
  let f : A → ↥S := fun P => ⟨List.ofFn (wpCode P.val), (hs _).mpr
    ⟨(wpLegal_iff _).mpr (wpCode_legal P.val), (wpZ_iff P.property.1 hn hk).mp P.property.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro P Q he
      have e : wpCode P.val = wpCode Q.val := List.ofFn_injective (congrArg Subtype.val he)
      apply Subtype.ext
      exact (wpBuild_code P.property.1).symm.trans
        ((congrArg wpBuild e).trans (wpBuild_code Q.property.1))
    · rintro ⟨l,hl⟩
      obtain ⟨hw,hg⟩ := (hs _).mp hl
      obtain ⟨w,rfl⟩ := wpOfFn_exists l ((wpFreq_length hg).trans k.blocks_sum)
      have he := wpCode_build ((wpLegal_iff w).mp hw)
      have hz := (wpZ_iff (wpBuild_nc w) hn hk).mpr (by rw [he]; exact hg)
      refine ⟨⟨wpBuild w,wpBuild_nc w,hz⟩, Subtype.ext ?_⟩
      change List.ofFn (wpCode (wpBuild w)) = List.ofFn w
      rw [he]
  change Nat.card A = m
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe, hm]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k
  obtain ⟨h,hp⟩ := wpCount k.blocks (fun _ hx => k.blocks_pos hx)
  rw [wpMult hn k _ h]
  exact ⟨rfl,hp⟩
