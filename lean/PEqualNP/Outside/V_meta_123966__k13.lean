import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123966__k13.Proof

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

section CellPermutation

def permIndex (xs : List ℕ) (i : Fin 25) : Fin 25 :=
  Fin.ofNat 25 (xs.getD i.val 0)

def permBits (p : Fin 25 → Fin 25) (n : ℕ) : ℕ :=
  enc (List.ofFn fun i : Fin 25 => n.testBit (p i).val)

lemma permBits_get (p : Fin 25 → Fin 25) (n i : ℕ) :
    (permBits p n).testBit i = if h : i < 25 then n.testBit (p ⟨i, h⟩).val else false := by
  rw [permBits, testBit_enc, List.getD_eq_getElem?_getD]
  by_cases h : i < 25
  · rw [dite_eq_left h, List.getElem?_eq_getElem (by simpa using h)]
    simp only [Option.getD_some, List.getElem_ofFn]
  · rw [dite_eq_right h, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    rfl

lemma permBits_zero (p : Fin 25 → Fin 25) : permBits p 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get]
  split <;> simp

lemma permBits_and (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x &&& y) = permBits p x &&& permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_land, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h]

lemma permBits_or (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x ||| y) = permBits p x ||| permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_lor, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h]

lemma permBits_xor (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x ^^^ y) = permBits p x ^^^ permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_xor, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h, Nat.testBit_xor]

def InCells (x : ℕ) : Prop := ∀ i, 25 ≤ i → x.testBit i = false

lemma permBits_back {p q : Fin 25 → Fin 25} (h : ∀ i, p (q i) = i) {x : ℕ}
    (hx : InCells x) : permBits q (permBits p x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get]
  by_cases hi : i < 25
  · rw [dite_eq_left hi, permBits_get, dite_eq_left (q ⟨i, hi⟩).isLt]
    change x.testBit (p (q ⟨i, hi⟩)).val = x.testBit i
    rw [h]
  · rw [dite_eq_right hi, hx i (Nat.le_of_not_lt hi)]

lemma permBits_ne {p q : Fin 25 → Fin 25} (h : ∀ i, p (q i) = i) {x y : ℕ}
    (hx : InCells x) (hy : InCells y) (hne : x ≠ y) : permBits p x ≠ permBits p y := by
  intro he
  have he' := congrArg (permBits q) he
  rw [permBits_back h hx, permBits_back h hy] at he'
  exact hne he'

lemma inCells_zero : InCells 0 := by intro i _; simp

lemma inCells_and {x y : ℕ} (hx : InCells x) : InCells (x &&& y) := by
  intro i hi
  simp [hx i hi]

lemma inCells_or {x y : ℕ} (hx : InCells x) (hy : InCells y) : InCells (x ||| y) := by
  intro i hi
  simp [hx i hi, hy i hi]

lemma inCells_xor {x y : ℕ} (hx : InCells x) (hy : InCells y) : InCells (x ^^^ y) := by
  intro i hi
  simp [Nat.testBit_xor, hx i hi, hy i hi]

lemma permuteBuild (p q : Fin 25 → Fin 25) (hinv : ∀ i, p (q i) = i)
    {M goal k : ℕ} (hM : InCells M) {s : Finset ℕ}
    (hs : ∀ x ∈ s, InCells x)
    (h : build (bopM M) (uopM M) goal k s) :
    build (bopM (permBits p M)) (uopM (permBits p M)) (permBits p goal) k (s.image (permBits p)) := by
  induction k generalizing s with
  | zero =>
    exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, h⟩ | ⟨a, ha, z, hz, h⟩
    · exact Or.inl (ih hs h)
    · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      have hzs : InCells z := hz.1.elim
        (fun e => e.symm ▸ inCells_and (hs a ha))
        (fun e => e.symm ▸ inCells_or (hs a ha) (hs b hb))
      have hgate : permBits p z ∈ bopM (permBits p M) (permBits p a) (permBits p b) := by
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_, permBits_ne hinv hzs hM hz.2.2⟩
        · rcases hz.1 with e | e
          · left; rw [e, permBits_and]
          · right; rw [e, permBits_or]
        · rw [← permBits_zero p]
          exact permBits_ne hinv hzs inCells_zero hz.2.1
      have hsmall : ∀ x ∈ insert z s, InCells x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hzs
        · exact hs x hx
      have hh := ih hsmall h
      rw [Finset.image_insert] at hh
      exact Or.inr (Or.inl ⟨permBits p a, Finset.mem_image_of_mem _ ha,
        permBits p b, Finset.mem_image_of_mem _ hb, permBits_ne hinv (hs a ha) (hs b hb) hab,
        permBits p z, hgate, hh⟩)
    · simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hzs : InCells z := hz.1.symm ▸ inCells_xor hM (hs a ha)
      have hgate : permBits p z ∈ uopM (permBits p M) (permBits p a) := by
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨?_, ?_, permBits_ne hinv hzs hM hz.2.2⟩
        · rw [hz.1, permBits_xor]
        · rw [← permBits_zero p]
          exact permBits_ne hinv hzs inCells_zero hz.2.1
      have hsmall : ∀ x ∈ insert z s, InCells x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hzs
        · exact hs x hx
      have hh := ih hsmall h
      rw [Finset.image_insert] at hh
      exact Or.inr (Or.inr ⟨permBits p a, Finset.mem_image_of_mem _ ha, permBits p z, hgate, hh⟩)

lemma transferLower {M M' k k' target target' : ℕ} (p q : Fin 25 → Fin 25)
    (hinv : ∀ i, p (q i) = i) (hM : M &&& CELL_FULL = M)
    (hmask : permBits p M = M')
    (hgoal : permBits p (target) = target')
    (hav : (avM M).image (permBits p) = avM M') (hk : k ≤ k')
    (h : ¬ build (bopM M') (uopM M') target' k' (avM M')) : ¬ build (bopM M) (uopM M) target k (avM M) := by
  have hMs : InCells M := by
    intro i hi
    have hc : CELL_FULL.testBit i = false := by
      rw [testBit_CELL]
      have hn : ¬ i < NM := by simpa [NM] using Nat.not_lt_of_le hi
      simp [hn]
    have he := congrArg (fun x : ℕ => x.testBit i) hM
    simpa [Nat.testBit_land, hc] using he.symm
  have hs : ∀ x ∈ avM M, InCells x := by
    intro x hx
    simp only [avM, Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx.1
    rw [Nat.and_comm]
    exact inCells_and hMs
  intro hc
  have hp := permuteBuild p q hinv hMs hs hc
  rw [hmask, hgoal, hav] at hp
  exact h (build_mono hp hk)

end CellPermutation

end CircP
end PEqualNP.Outside.V_meta_123966__k13.Proof

namespace PEqualNP.Outside.V_meta_123966__k13.Proof.Previous
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def word0 : Nat := (2^96-1)
def word1 : Nat := ((0x20820820*2^72+0x820820820820820820)*2^72+0x820820820820820820)
def word2 : Nat := ((0x238e38e3*2^72+0x8e38e38e38e38e38e3)*2^72+0x8e28a28a28a1861861)
def TARGET_FULL : ℕ := 22658371
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def inpw_0 : List W := mkInpw 16220640 5341504 []

abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 16220640 5341504 10879136 0xfffffffff 0 k s.ls s.pz s.ws

abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 16220640 5341504 10879136 0xfffffffff 0 0 7 [] inpw_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0_p0 : ((rs_0).take 8).all (fn_0 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0_p1 : (((rs_0).drop 8).take 11).all (fn_0 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0_p2 : ((rs_0).drop 19).all (fn_0 7) = true := by decide +kernel

lemma ok_0 : (rs_0).all (fn_0 7) = true :=
  all_first rs_0 (fn_0 7) 8 ok_0_p0 (all_next rs_0 (fn_0 7) 8 11 ok_0_p1 ok_0_p2)

lemma sub_0 : SubRefute 16220640 7 :=
  prove_submat chk_0 ball_nil ok_0

def inpw_1 : List W := mkInpw 7576800 5348416 []

abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 7576800 5348416 2228384 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 7576800 5348416 2228384 0xffffffff 0 0 6 [] inpw_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 6) = true := by decide +kernel

lemma sub_1 : SubRefute 7576800 6 :=
  prove_submat chk_1 ball_nil ok_1

def inpw_2 : List W := mkInpw 11906400 1158464 []

abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 11906400 1158464 10747936 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 11906400 1158464 10747936 0xffffffff 0 0 6 [] inpw_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 6) = true := by decide +kernel

lemma sub_2 : SubRefute 11906400 6 :=
  prove_submat chk_2 ball_nil ok_2

def inpw_3 : List W := mkInpw 14071200 5289216 []

abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 14071200 5289216 8781984 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 14071200 5289216 8781984 0x7ffffffff 0 0 6 [] inpw_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 6) = true := by decide +kernel

lemma sub_3 : SubRefute 14071200 6 :=
  prove_submat chk_3 ball_nil ok_3

def inpw_4 : List W := mkInpw 15153600 4274496 []

abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 15153600 4274496 10879104 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 15153600 4274496 10879104 0x7ffffffff 0 0 6 [] inpw_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 6) = true := by decide +kernel

lemma sub_4 : SubRefute 15153600 6 :=
  prove_submat chk_4 ball_nil ok_4

def inpw_5 : List W := mkInpw 16236000 5356864 [(16220640,8),(7576800,7),(11906400,7),(14071200,7),(15153600,7)]

abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 16236000 5356864 10879136 0xfffffffffffffff 545392672 k s.ls s.pz s.ws

abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffffffffffffff 545392672 562436192 8)).map (fun l => ⟨0, Nat.sub 562436192 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 16236000 5356864 10879136 0xfffffffffffffff 545392672 562436192 8 [(16220640,8),(7576800,7),(11906400,7),(14071200,7),(15153600,7)] inpw_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 8) = true := by decide +kernel

lemma sub_5 : SubRefute 16236000 8 :=
  prove_submat chk_5 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_4 ball_nil))))) ok_5

def inpw_6 : List W := mkInpw 20565600 18451520 []

abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 20565600 18451520 2114080 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 20565600 18451520 2114080 0xffffffff 0 0 6 [] inpw_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 6) = true := by decide +kernel

lemma sub_6 : SubRefute 20565600 6 :=
  prove_submat chk_6 ball_nil ok_6

def inpw_7 : List W := mkInpw 23812800 21567552 []

abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 23812800 21567552 2245248 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 23812800 21567552 2245248 0x7ffffffff 0 0 6 [] inpw_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 6) = true := by decide +kernel

lemma sub_7 : SubRefute 23812800 6 :=
  prove_submat chk_7 ball_nil ok_7

def inpw_8 : List W := mkInpw 24895200 22649920 [(7576800,7),(20565600,7),(23812800,7)]

abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 24895200 22649920 2245280 0xfffffffffffffff 133152 k s.ls s.pz s.ws

abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffffffffffffff 133152 137313 8)).map (fun l => ⟨0, Nat.sub 137313 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 24895200 22649920 2245280 0xfffffffffffffff 133152 137313 8 [(7576800,7),(20565600,7),(23812800,7)] inpw_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p0 : ((rs_8).take 3).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p1 : (((rs_8).drop 3).take 4).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p2 : (((rs_8).drop 7).take 8).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p3 : (((rs_8).drop 15).take 2).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p4 : (((rs_8).drop 17).take 2).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p5 : (((rs_8).drop 19).take 5).all (fn_8 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8_p6 : ((rs_8).drop 24).all (fn_8 8) = true := by decide +kernel

lemma ok_8 : (rs_8).all (fn_8 8) = true :=
  all_first rs_8 (fn_8 8) 3 ok_8_p0 (all_next rs_8 (fn_8 8) 3 4 ok_8_p1 (all_next rs_8 (fn_8 8) 7 8 ok_8_p2 (all_next rs_8 (fn_8 8) 15 2 ok_8_p3 (all_next rs_8 (fn_8 8) 17 2 ok_8_p4 (all_next rs_8 (fn_8 8) 19 5 ok_8_p5 ok_8_p6)))))

lemma sub_8 : SubRefute 24895200 8 :=
  prove_submat chk_8 (ball_cons sub_1 (ball_cons sub_6 (ball_cons sub_7 ball_nil))) ok_8

def inpw_9 : List W := mkInpw 913248 634176 []

abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 913248 634176 279072 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 913248 634176 279072 0xffffffff 0 0 6 [] inpw_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 6) = true := by decide +kernel

lemma sub_9 : SubRefute 913248 6 :=
  prove_submat chk_9 ball_nil ok_9

def inpw_10 : List W := mkInpw 28340064 17837376 []

abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 28340064 17837376 10502688 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 28340064 17837376 10502688 0x7ffffffff 0 0 6 [] inpw_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 6) = true := by decide +kernel

lemma sub_10 : SubRefute 28340064 6 :=
  prove_submat chk_10 ball_nil ok_10

def inpw_11 : List W := mkInpw 29197152 18448704 []

abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 29197152 18448704 10748448 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 29197152 18448704 10748448 0x7ffffffff 0 0 6 [] inpw_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 6) = true := by decide +kernel

lemma sub_11 : SubRefute 29197152 6 :=
  prove_submat chk_11 ball_nil ok_11

def inpw_12 : List W := mkInpw 29223936 18459648 []

abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 29223936 18459648 10764288 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 29223936 18459648 10764288 0xffffffff 0 0 6 [] inpw_12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 6) = true := by decide +kernel

lemma sub_12 : SubRefute 29223936 6 :=
  prove_submat chk_12 ball_nil ok_12

def inpw_13 : List W := mkInpw 27060000 18392320 []

abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 27060000 18392320 8667680 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 27060000 18392320 8667680 0x7ffffffff 0 0 6 [] inpw_13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 6) = true := by decide +kernel

lemma sub_13 : SubRefute 27060000 6 :=
  prove_submat chk_13 ball_nil ok_13

def inpw_14 : List W := mkInpw 28142400 17377600 []

abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 28142400 17377600 10764800 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 28142400 17377600 10764800 0x7ffffffff 0 0 6 [] inpw_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 6) = true := by decide +kernel

lemma sub_14 : SubRefute 28142400 6 :=
  prove_submat chk_14 ball_nil ok_14

def inpw_15 : List W := mkInpw 29224800 18459968 [(913248,7),(28340064,7),(29197152,7),(29223936,7),(11906400,7),(20565600,7),(27060000,7),(28142400,7)]

abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 29224800 18459968 10764832 0xfffffffffffffff 142971416741920 k s.ls s.pz s.ws

abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffffffffffffff 142971416741920 147439273515105 8)).map (fun l => ⟨0, Nat.sub 147439273515105 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 29224800 18459968 10764832 0xfffffffffffffff 142971416741920 147439273515105 8 [(913248,7),(28340064,7),(29197152,7),(29223936,7),(11906400,7),(20565600,7),(27060000,7),(28142400,7)] inpw_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 8) = true := by decide +kernel

lemma sub_15 : SubRefute 29224800 8 :=
  prove_submat chk_15 (ball_cons sub_9 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_2 (ball_cons sub_6 (ball_cons sub_13 (ball_cons sub_14 ball_nil)))))))) ok_15

def inpw_16 : List W := mkInpw 30307200 21508352 []

abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 30307200 21508352 8798848 0xfffffffff 0 k s.ls s.pz s.ws

abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 30307200 21508352 8798848 0xfffffffff 0 0 7 [] inpw_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16_p0 : ((rs_16).take 8).all (fn_16 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16_p1 : (((rs_16).drop 8).take 11).all (fn_16 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16_p2 : ((rs_16).drop 19).all (fn_16 7) = true := by decide +kernel

lemma ok_16 : (rs_16).all (fn_16 7) = true :=
  all_first rs_16 (fn_16 7) 8 ok_16_p0 (all_next rs_16 (fn_16 7) 8 11 ok_16_p1 ok_16_p2)

lemma sub_16 : SubRefute 30307200 7 :=
  prove_submat chk_16 ball_nil ok_16

def inpw_17 : List W := mkInpw 980896 570624 []

abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 980896 570624 410272 0xfffffffff 0 k s.ls s.pz s.ws

abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 980896 570624 410272 0xfffffffff 0 0 6 [] inpw_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 6) = true := by decide +kernel

lemma sub_17 : SubRefute 980896 6 :=
  prove_submat chk_17 ball_nil ok_17

def inpw_18 : List W := mkInpw 31388672 22590464 []

abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 31388672 22590464 8798208 0xffffffff 0 k s.ls s.pz s.ws

abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 31388672 22590464 8798208 0xffffffff 0 0 6 [] inpw_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 6) = true := by decide +kernel

lemma sub_18 : SubRefute 31388672 6 :=
  prove_submat chk_18 ball_nil ok_18

def inpw_19 : List W := mkInpw 31389600 22590720 [(30307200,8),(980896,7),(31388672,7),(14071200,7),(27060000,7)]

abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 31389600 22590720 8798880 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws

abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0x7fffffffffffffff 545392672 562436192 8)).map (fun l => ⟨0, Nat.sub 562436192 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 31389600 22590720 8798880 0x7fffffffffffffff 545392672 562436192 8 [(30307200,8),(980896,7),(31388672,7),(14071200,7),(27060000,7)] inpw_19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 8) = true := by decide +kernel

lemma sub_19 : SubRefute 31389600 8 :=
  prove_submat chk_19 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_3 (ball_cons sub_13 ball_nil))))) ok_19

def inpw_20 : List W := mkInpw 32441280 21561664 []

abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 32441280 21561664 10879616 0xfffffffff 0 k s.ls s.pz s.ws

abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 32441280 21561664 10879616 0xfffffffff 0 0 7 [] inpw_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20_p0 : ((rs_20).take 8).all (fn_20 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20_p1 : (((rs_20).drop 8).take 11).all (fn_20 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20_p2 : ((rs_20).drop 19).all (fn_20 7) = true := by decide +kernel

lemma ok_20 : (rs_20).all (fn_20 7) = true :=
  all_first rs_20 (fn_20 7) 8 ok_20_p0 (all_next rs_20 (fn_20 7) 8 11 ok_20_p1 ok_20_p2)

lemma sub_20 : SubRefute 32441280 7 :=
  prove_submat chk_20 ball_nil ok_20

def inpw_21 : List W := mkInpw 1014720 604480 []

abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 1014720 604480 410240 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 1014720 604480 410240 0x7ffffffff 0 0 6 [] inpw_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 6) = true := by decide +kernel

lemma sub_21 : SubRefute 1014720 6 :=
  prove_submat chk_21 ball_nil ok_21

def inpw_22 : List W := mkInpw 31488960 20986176 []

abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 31488960 20986176 10502784 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 31488960 20986176 10502784 0x7ffffffff 0 0 6 [] inpw_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 6) = true := by decide +kernel

lemma sub_22 : SubRefute 31488960 6 :=
  prove_submat chk_22 ball_nil ok_22

def inpw_23 : List W := mkInpw 32471040 21575680 []

abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 32471040 21575680 10895360 0x7ffffffff 0 k s.ls s.pz s.ws

abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 32471040 21575680 10895360 0x7ffffffff 0 0 6 [] inpw_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 6) = true := by decide +kernel

lemma sub_23 : SubRefute 32471040 6 :=
  prove_submat chk_23 ball_nil ok_23

def inpw_24 : List W := mkInpw 32472000 21576000 [(32441280,8),(30307200,8),(1014720,7),(31488960,7),(32471040,7),(15153600,7),(23812800,7),(28142400,7)]

abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 32472000 21576000 10896000 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws

abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0x7fffffffffffffff 142971416741920 147439273515040 8)).map (fun l => ⟨0, Nat.sub 147439273515040 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 32472000 21576000 10896000 0x7fffffffffffffff 142971416741920 147439273515040 8 [(32441280,8),(30307200,8),(1014720,7),(31488960,7),(32471040,7),(15153600,7),(23812800,7),(28142400,7)] inpw_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 8) = true := by decide +kernel

lemma sub_24 : SubRefute 32472000 8 :=
  prove_submat chk_24 (ball_cons sub_20 (ball_cons sub_16 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_4 (ball_cons sub_7 (ball_cons sub_14 ball_nil)))))))) ok_24

def inpw_25 : List W := mkInpw 1048544 638272 [(913248,7),(980896,7),(1014720,7)]

abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 1048544 638272 410272 0x3fffffffffffff 133152 k s.ls s.pz s.ws

abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0x3fffffffffffff 133152 133152 7)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 1048544 638272 410272 0x3fffffffffffff 133152 133152 7 [(913248,7),(980896,7),(1014720,7)] inpw_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 7) = true := by decide +kernel

lemma sub_25 : SubRefute 1048544 7 :=
  prove_submat chk_25 (ball_cons sub_9 (ball_cons sub_17 (ball_cons sub_21 ball_nil))) ok_25

def inpw_26 : List W := mkInpw 33522656 22643008 [(29197152,7)]

abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 33522656 22643008 10879648 0xffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 33522656 22643008 10879648 0xffffffffffffff 32 32 7 [(29197152,7)] inpw_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 7) = true := by decide +kernel

lemma sub_26 : SubRefute 33522656 7 :=
  prove_submat chk_26 (ball_cons sub_11 ball_nil) ok_26

def inpw_27 : List W := mkInpw 33553408 22658048 [(29223936,7),(31388672,7),(32471040,7)]

abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 33553408 22658048 10895360 0x3ffffffffffff 133152 k s.ls s.pz s.ws

abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0x3ffffffffffff 133152 133152 7)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 33553408 22658048 10895360 0x3ffffffffffff 133152 133152 7 [(29223936,7),(31388672,7),(32471040,7)] inpw_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 7) = true := by decide +kernel

lemma sub_27 : SubRefute 33553408 7 :=
  prove_submat chk_27 (ball_cons sub_12 (ball_cons sub_18 (ball_cons sub_23 ball_nil))) ok_27

def inpw_28 : List W := mkInpw 32538592 22035776 []

abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 32538592 22035776 10502816 0x3fffffffffffff 0 k s.ls s.pz s.ws

abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0x3fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 32538592 22035776 10502816 0x3fffffffffffff 0 0 6 [] inpw_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 6) = true := by decide +kernel

lemma sub_28 : SubRefute 32538592 6 :=
  prove_submat chk_28 ball_nil ok_28

def inpw_29 : List W := mkInpw 33554400 22658368 [(16236000,9),(24895200,9),(29224800,9),(31389600,9),(32472000,9),(1048544,8),(33522656,8),(33553408,8),(16220640,8),(32441280,8),(30307200,8),(32538592,7),(913248,7),(980896,7),(1014720,7),(28340064,7),(31488960,7),(29197152,7),(29223936,7),(31388672,7),(32471040,7),(7576800,7),(11906400,7),(14071200,7),(15153600,7),(20565600,7),(23812800,7),(27060000,7),(28142400,7)]

abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 33554400 22658368 10896032 word0 word1 k s.ls s.pz s.ws

abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot word0 word1 word2 10)).map (fun l => ⟨0, Nat.sub word2 (sumC l), l⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 33554400 22658368 10896032 word0 word1 word2 10 [(16236000,9),(24895200,9),(29224800,9),(31389600,9),(32472000,9),(1048544,8),(33522656,8),(33553408,8),(16220640,8),(32441280,8),(30307200,8),(32538592,7),(913248,7),(980896,7),(1014720,7),(28340064,7),(31488960,7),(29197152,7),(29223936,7),(31388672,7),(32471040,7),(7576800,7),(11906400,7),(14071200,7),(15153600,7),(20565600,7),(23812800,7),(27060000,7),(28142400,7)] inpw_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p0 : ((rs_29).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p1 : (((rs_29).drop 1).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k2 : List St := (((rs_29).drop 2).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s2_p0 : ((ok_29_k2).take 6).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s2_p1 : (((ok_29_k2).drop 6).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s2_p2 : (((ok_29_k2).drop 13).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s2_p3 : ((ok_29_k2).drop 20).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s2 : (ok_29_k2).all (fn_29 9) = true :=
  all_first ok_29_k2 (fn_29 9) 6 ok_29_s2_p0 (all_next ok_29_k2 (fn_29 9) 6 7 ok_29_s2_p1 (all_next ok_29_k2 (fn_29 9) 13 7 ok_29_s2_p2 ok_29_s2_p3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p2 : (((rs_29).drop 2).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 2).take 1) (by decide +kernel) ok_29_s2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p3 : (((rs_29).drop 3).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p4 : (((rs_29).drop 4).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p5 : (((rs_29).drop 5).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p6 : (((rs_29).drop 6).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p7 : (((rs_29).drop 7).take 1).all (fn_29 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p8 : (((rs_29).drop 8).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k9 : List St := (((rs_29).drop 9).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s9_p0 : ((ok_29_k9).take 14).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s9_p1 : ((ok_29_k9).drop 14).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s9 : (ok_29_k9).all (fn_29 9) = true :=
  all_first ok_29_k9 (fn_29 9) 14 ok_29_s9_p0 ok_29_s9_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p9 : (((rs_29).drop 9).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 9).take 1) (by decide +kernel) ok_29_s9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p10 : (((rs_29).drop 10).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k11 : List St := (((rs_29).drop 11).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s11_p0 : ((ok_29_k11).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s11_p1 : (((ok_29_k11).drop 7).take 2).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s11_p2 : ((ok_29_k11).drop 9).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s11 : (ok_29_k11).all (fn_29 9) = true :=
  all_first ok_29_k11 (fn_29 9) 7 ok_29_s11_p0 (all_next ok_29_k11 (fn_29 9) 7 2 ok_29_s11_p1 ok_29_s11_p2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p11 : (((rs_29).drop 11).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 11).take 1) (by decide +kernel) ok_29_s11

def ok_29_k12 : List St := (((rs_29).drop 12).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s12_p0 : ((ok_29_k12).take 12).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s12_p1 : ((ok_29_k12).drop 12).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s12 : (ok_29_k12).all (fn_29 9) = true :=
  all_first ok_29_k12 (fn_29 9) 12 ok_29_s12_p0 ok_29_s12_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p12 : (((rs_29).drop 12).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 12).take 1) (by decide +kernel) ok_29_s12

def ok_29_k13 : List St := (((rs_29).drop 13).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s13_p0 : ((ok_29_k13).take 3).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s13_p1 : ((ok_29_k13).drop 3).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s13 : (ok_29_k13).all (fn_29 9) = true :=
  all_first ok_29_k13 (fn_29 9) 3 ok_29_s13_p0 ok_29_s13_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p13 : (((rs_29).drop 13).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 13).take 1) (by decide +kernel) ok_29_s13

def ok_29_k14 : List St := (((rs_29).drop 14).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s14_p0 : ((ok_29_k14).take 12).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s14_p1 : (((ok_29_k14).drop 12).take 6).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s14_p2 : ((ok_29_k14).drop 18).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s14 : (ok_29_k14).all (fn_29 9) = true :=
  all_first ok_29_k14 (fn_29 9) 12 ok_29_s14_p0 (all_next ok_29_k14 (fn_29 9) 12 6 ok_29_s14_p1 ok_29_s14_p2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p14 : (((rs_29).drop 14).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 14).take 1) (by decide +kernel) ok_29_s14

def ok_29_k15 : List St := (((rs_29).drop 15).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s15_p0 : ((ok_29_k15).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s15_p1 : ((ok_29_k15).drop 7).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s15 : (ok_29_k15).all (fn_29 9) = true :=
  all_first ok_29_k15 (fn_29 9) 7 ok_29_s15_p0 ok_29_s15_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p15 : (((rs_29).drop 15).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 15).take 1) (by decide +kernel) ok_29_s15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p16 : (((rs_29).drop 16).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k17 : List St := (((rs_29).drop 17).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s17_p0 : ((ok_29_k17).take 13).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s17_p1 : ((ok_29_k17).drop 13).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s17 : (ok_29_k17).all (fn_29 9) = true :=
  all_first ok_29_k17 (fn_29 9) 13 ok_29_s17_p0 ok_29_s17_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p17 : (((rs_29).drop 17).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 17).take 1) (by decide +kernel) ok_29_s17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p18 : (((rs_29).drop 18).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k19 : List St := (((rs_29).drop 19).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s19_p0 : ((ok_29_k19).take 14).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s19_p1 : ((ok_29_k19).drop 14).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s19 : (ok_29_k19).all (fn_29 9) = true :=
  all_first ok_29_k19 (fn_29 9) 14 ok_29_s19_p0 ok_29_s19_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p19 : (((rs_29).drop 19).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 19).take 1) (by decide +kernel) ok_29_s19

def ok_29_k20 : List St := (((rs_29).drop 20).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s20_p0 : ((ok_29_k20).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s20_p1 : ((ok_29_k20).drop 7).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s20 : (ok_29_k20).all (fn_29 9) = true :=
  all_first ok_29_k20 (fn_29 9) 7 ok_29_s20_p0 ok_29_s20_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p20 : (((rs_29).drop 20).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 20).take 1) (by decide +kernel) ok_29_s20

def ok_29_k21 : List St := (((rs_29).drop 21).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s21_p0 : ((ok_29_k21).take 8).all (fn_29 9) = true := by decide +kernel

def ok_29_s21_k1 : List St := (((ok_29_k21).drop 8).take 1).flatMap (kidsL 33554400 word0 word1 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s21_s1_p0 : ((ok_29_s21_k1).take 8).all (fn_29 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s21_s1_p1 : ((ok_29_s21_k1).drop 8).all (fn_29 8) = true := by decide +kernel

lemma ok_29_s21_s1 : (ok_29_s21_k1).all (fn_29 8) = true :=
  all_first ok_29_s21_k1 (fn_29 8) 8 ok_29_s21_s1_p0 ok_29_s21_s1_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s21_p1 : (((ok_29_k21).drop 8).take 1).all (fn_29 9) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 6 (((ok_29_k21).drop 8).take 1) (by decide +kernel) ok_29_s21_s1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s21_p2 : ((ok_29_k21).drop 9).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s21 : (ok_29_k21).all (fn_29 9) = true :=
  all_first ok_29_k21 (fn_29 9) 8 ok_29_s21_p0 (all_next ok_29_k21 (fn_29 9) 8 1 ok_29_s21_p1 ok_29_s21_p2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p21 : (((rs_29).drop 21).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 21).take 1) (by decide +kernel) ok_29_s21

def ok_29_k22 : List St := (((rs_29).drop 22).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s22_p0 : ((ok_29_k22).take 7).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s22_p1 : (((ok_29_k22).drop 7).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s22_p2 : (((ok_29_k22).drop 12).take 1).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s22_p3 : ((ok_29_k22).drop 13).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s22 : (ok_29_k22).all (fn_29 9) = true :=
  all_first ok_29_k22 (fn_29 9) 7 ok_29_s22_p0 (all_next ok_29_k22 (fn_29 9) 7 5 ok_29_s22_p1 (all_next ok_29_k22 (fn_29 9) 12 1 ok_29_s22_p2 ok_29_s22_p3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p22 : (((rs_29).drop 22).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 22).take 1) (by decide +kernel) ok_29_s22

def ok_29_k23 : List St := (((rs_29).drop 23).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s23_p0 : ((ok_29_k23).take 3).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s23_p1 : (((ok_29_k23).drop 3).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s23_p2 : ((ok_29_k23).drop 8).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s23 : (ok_29_k23).all (fn_29 9) = true :=
  all_first ok_29_k23 (fn_29 9) 3 ok_29_s23_p0 (all_next ok_29_k23 (fn_29 9) 3 5 ok_29_s23_p1 ok_29_s23_p2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p23 : (((rs_29).drop 23).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 23).take 1) (by decide +kernel) ok_29_s23

def ok_29_k24 : List St := (((rs_29).drop 24).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s24_p0 : ((ok_29_k24).take 11).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s24_p1 : (((ok_29_k24).drop 11).take 2).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s24_p2 : (((ok_29_k24).drop 13).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s24_p3 : ((ok_29_k24).drop 18).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s24 : (ok_29_k24).all (fn_29 9) = true :=
  all_first ok_29_k24 (fn_29 9) 11 ok_29_s24_p0 (all_next ok_29_k24 (fn_29 9) 11 2 ok_29_s24_p1 (all_next ok_29_k24 (fn_29 9) 13 5 ok_29_s24_p2 ok_29_s24_p3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p24 : (((rs_29).drop 24).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 24).take 1) (by decide +kernel) ok_29_s24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p25 : (((rs_29).drop 25).take 1).all (fn_29 10) = true := by decide +kernel

def ok_29_k26 : List St := (((rs_29).drop 26).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s26_p0 : ((ok_29_k26).take 19).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s26_p1 : ((ok_29_k26).drop 19).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s26 : (ok_29_k26).all (fn_29 9) = true :=
  all_first ok_29_k26 (fn_29 9) 19 ok_29_s26_p0 ok_29_s26_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p26 : (((rs_29).drop 26).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 26).take 1) (by decide +kernel) ok_29_s26

def ok_29_k27 : List St := (((rs_29).drop 27).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s27_p0 : ((ok_29_k27).take 15).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s27_p1 : (((ok_29_k27).drop 15).take 12).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s27_p2 : ((ok_29_k27).drop 27).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s27 : (ok_29_k27).all (fn_29 9) = true :=
  all_first ok_29_k27 (fn_29 9) 15 ok_29_s27_p0 (all_next ok_29_k27 (fn_29 9) 15 12 ok_29_s27_p1 ok_29_s27_p2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p27 : (((rs_29).drop 27).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 27).take 1) (by decide +kernel) ok_29_s27

def ok_29_k28 : List St := (((rs_29).drop 28).take 1).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s28_p0 : ((ok_29_k28).take 11).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s28_p1 : ((ok_29_k28).drop 11).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s28 : (ok_29_k28).all (fn_29 9) = true :=
  all_first ok_29_k28 (fn_29 9) 11 ok_29_s28_p0 ok_29_s28_p1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p28 : (((rs_29).drop 28).take 1).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 (((rs_29).drop 28).take 1) (by decide +kernel) ok_29_s28

def ok_29_k29 : List St := ((rs_29).drop 29).flatMap (kidsL 33554400 word0 word1 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p0 : ((ok_29_k29).take 4).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p1 : (((ok_29_k29).drop 4).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p2 : (((ok_29_k29).drop 9).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p3 : (((ok_29_k29).drop 14).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p4 : (((ok_29_k29).drop 19).take 5).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p5 : (((ok_29_k29).drop 24).take 13).all (fn_29 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_s29_p6 : ((ok_29_k29).drop 37).all (fn_29 9) = true := by decide +kernel

lemma ok_29_s29 : (ok_29_k29).all (fn_29 9) = true :=
  all_first ok_29_k29 (fn_29 9) 4 ok_29_s29_p0 (all_next ok_29_k29 (fn_29 9) 4 5 ok_29_s29_p1 (all_next ok_29_k29 (fn_29 9) 9 5 ok_29_s29_p2 (all_next ok_29_k29 (fn_29 9) 14 5 ok_29_s29_p3 (all_next ok_29_k29 (fn_29 9) 19 5 ok_29_s29_p4 (all_next ok_29_k29 (fn_29 9) 24 13 ok_29_s29_p5 ok_29_s29_p6)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29_p29 : ((rs_29).drop 29).all (fn_29 10) = true :=
  expand_refute 33554400 22658368 10896032 word0 word1 7 ((rs_29).drop 29) (by decide +kernel) ok_29_s29

lemma ok_29 : (rs_29).all (fn_29 10) = true :=
  all_first rs_29 (fn_29 10) 1 ok_29_p0 (all_next rs_29 (fn_29 10) 1 1 ok_29_p1 (all_next rs_29 (fn_29 10) 2 1 ok_29_p2 (all_next rs_29 (fn_29 10) 3 1 ok_29_p3 (all_next rs_29 (fn_29 10) 4 1 ok_29_p4 (all_next rs_29 (fn_29 10) 5 1 ok_29_p5 (all_next rs_29 (fn_29 10) 6 1 ok_29_p6 (all_next rs_29 (fn_29 10) 7 1 ok_29_p7 (all_next rs_29 (fn_29 10) 8 1 ok_29_p8 (all_next rs_29 (fn_29 10) 9 1 ok_29_p9 (all_next rs_29 (fn_29 10) 10 1 ok_29_p10 (all_next rs_29 (fn_29 10) 11 1 ok_29_p11 (all_next rs_29 (fn_29 10) 12 1 ok_29_p12 (all_next rs_29 (fn_29 10) 13 1 ok_29_p13 (all_next rs_29 (fn_29 10) 14 1 ok_29_p14 (all_next rs_29 (fn_29 10) 15 1 ok_29_p15 (all_next rs_29 (fn_29 10) 16 1 ok_29_p16 (all_next rs_29 (fn_29 10) 17 1 ok_29_p17 (all_next rs_29 (fn_29 10) 18 1 ok_29_p18 (all_next rs_29 (fn_29 10) 19 1 ok_29_p19 (all_next rs_29 (fn_29 10) 20 1 ok_29_p20 (all_next rs_29 (fn_29 10) 21 1 ok_29_p21 (all_next rs_29 (fn_29 10) 22 1 ok_29_p22 (all_next rs_29 (fn_29 10) 23 1 ok_29_p23 (all_next rs_29 (fn_29 10) 24 1 ok_29_p24 (all_next rs_29 (fn_29 10) 25 1 ok_29_p25 (all_next rs_29 (fn_29 10) 26 1 ok_29_p26 (all_next rs_29 (fn_29 10) 27 1 ok_29_p27 (all_next rs_29 (fn_29 10) 28 1 ok_29_p28 ok_29_p29))))))))))))))))))))))))))))

lemma sub_29 : SubRefute 33554400 10 :=
  prove_submat chk_29 (ball_cons sub_5 (ball_cons sub_8 (ball_cons sub_15 (ball_cons sub_19 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_0 (ball_cons sub_20 (ball_cons sub_16 (ball_cons sub_28 (ball_cons sub_9 (ball_cons sub_17 (ball_cons sub_21 (ball_cons sub_10 (ball_cons sub_22 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_18 (ball_cons sub_23 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_13 (ball_cons sub_14 ball_nil))))))))))))))))))))))))))))) ok_29

end PEqualNP.Outside.V_meta_123966__k13.Proof.Previous

namespace PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def TARGET_FULL : ℕ := 22658443
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 16) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, by have := hc.2; omega⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hsmall := (hL_chk _ hmem).2
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hsmall := (hL_chk _ hmem).2
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2


def pairMask (M : ℕ) : ℕ := 2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1
def laneWords (M : ℕ) (ls : List (ℕ × ℕ)) := mkInpw M (TARGET_FULL &&& M) ls
def admissible (M K : ℕ) (ls : List (ℕ × ℕ)) : Bool :=
  checkNode M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
    (pairMask M) (packedGuard ls.length) (packedBInit K ls) K ls (laneWords M ls)
def nonePass (M K : ℕ) (ls : List (ℕ × ℕ)) : Bool :=
  let initial := packedBInit K ls
  let guard := packedGuard ls.length
  let masks := pairMask M
  let target := TARGET_FULL &&& M
  let candidates := (laneWords M ls).sublists.filter (okRoot masks guard initial K)
  (candidates.map (fun l => (⟨0, Nat.sub initial (sumC l), l⟩ : St))).all
    (fun s => !noptF M target (M ^^^ target) masks guard K s.ls s.pz s.ws)
theorem certifyMask {M K : ℕ} {ls : List (ℕ × ℕ)} (hv : admissible M K ls = true)
    (hl : ∀ p ∈ ls, SubRefute p.1 (p.2-1)) (hn : nonePass M K ls = true) : SubRefute M K :=
  prove_submat (M := M) (target := TARGET_FULL &&& M) (ngoal := M ^^^ (TARGET_FULL &&& M))
    (m60 := pairMask M) (guard := packedGuard ls.length) (binit := packedBInit K ls) (K := K)
    (lanes := ls) (inpw := laneWords M ls) hv hl hn
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref984030 : SubRefute 984030 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref31458270 : SubRefute 31458270 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref32440350 : SubRefute 32440350 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref32441280 : SubRefute 32441280 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref23790294 : SubRefute 23790294 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref28115802 : SubRefute 28115802 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref30278556 : SubRefute 30278556 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref32441310 : SubRefute 32441310 9 :=
  certifyMask (ls := [(984030, 8), (31458270, 8), (32440350, 8), (32441280, 8), (23790294, 8), (28115802, 8), (30278556, 8)]) (by decide +kernel) (ball_cons ref984030 (ball_cons ref31458270 (ball_cons ref32440350 (ball_cons ref32441280 (ball_cons ref23790294 (ball_cons ref28115802 (ball_cons ref30278556 ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref24117271 : SubRefute 24117271 4 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref28311579 : SubRefute 28311579 4 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref30408733 : SubRefute 30408733 4 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref33521695 : SubRefute 33521695 8 :=
  certifyMask (ls := [(32440350, 8), (24117271, 5), (28311579, 5), (30408733, 5)]) (by decide +kernel) (ball_cons ref32440350 (ball_cons ref24117271 (ball_cons ref28311579 (ball_cons ref30408733 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref24871671 : SubRefute 24871671 8 :=
  certifyMask (ls := [(23790294, 8)]) (by decide +kernel) (ball_cons ref23790294 ball_nil) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref29197179 : SubRefute 29197179 8 :=
  certifyMask (ls := [(28115802, 8)]) (by decide +kernel) (ball_cons ref28115802 ball_nil) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref31359933 : SubRefute 31359933 8 :=
  certifyMask (ls := [(30278556, 8)]) (by decide +kernel) (ball_cons ref30278556 ball_nil) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref951229 : SubRefute 951229 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref16220640 : SubRefute 16220640 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref33522687 : SubRefute 33522687 10 :=
  certifyMask (ls := [(32441310, 10), (33521695, 9), (24871671, 9), (29197179, 9), (31359933, 9), (951229, 8), (16220640, 8)]) (by decide +kernel) (ball_cons ref32441310 (ball_cons ref33521695 (ball_cons ref24871671 (ball_cons ref29197179 (ball_cons ref31359933 (ball_cons ref951229 (ball_cons ref16220640 ball_nil))))))) (by decide +kernel)

def p1 : Fin 25 → Fin 25 := permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24, 15, 17, 16, 18, 19]
def q1 : Fin 25 → Fin 25 := permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24, 15, 17, 16, 18, 19]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref33554400 : SubRefute 33554400 10 :=
  transferLower (M := 33554400) (M' := 33554400) (k := 10) (k' := 10)
    (target := TARGET_FULL &&& 33554400) (target' := Previous.TARGET_FULL &&& 33554400)
    p1 q1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl Previous.sub_29


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ref33554431 : SubRefute 33554431 11 :=
  certifyMask (ls := [(33522687, 11), (33554400, 11)]) (by decide +kernel) (ball_cons ref33522687 (ball_cons ref33554400 ball_nil)) (by decide +kernel)
theorem main_refute : SubRefute CELL_FULL 11 := ref33554431
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (22658443 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (22658443 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb


theorem floorValue (C : Circuit) (fan : FanInTwo C)
    (rep : PEqualNP.Represents.Represents
      (fun (i j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) :
    12 ≤ C.size := by
  by_contra! h
  exact refute_core C fan (by omega) rep
end PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors

open PEqualNP.Outside.V_meta_123966__k13.Proof PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors
namespace PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen


def lanes : List (ℕ × ℕ) := [(33522687, 11), (33554400, 11), (31389629, 11), (32472030, 11), (32441310, 10), (1048575, 10), (32538623, 10), (33553439, 10), (16236015, 10), (24895223, 10), (29224827, 10), (33521695, 9), (15153614, 9), (980925, 9), (1014750, 9), (30439357, 9), (31488990, 9), (16220655, 9), (24871671, 9), (29197179, 9), (31359933, 9), (31388701, 9), (32471070, 9), (16236000, 9), (24895200, 9), (29224800, 9), (31389600, 9), (32472000, 9), (951229, 8), (984030, 8), (31458270, 8), (32440350, 8), (16220640, 8), (32441280, 8), (15139278, 8), (23790294, 8)]

def bits : ℕ := ((1073741823 * 1152921504606846976 + 1152921504606846975) * 1152921504606846976 + 1152921504606846975)

def guard : ℕ := (((34905131040 * 1152921504606846976 + 585610922974906400) * 1152921504606846976 + 585610922974906400) * 1152921504606846976 + 585610922974906400)

def initial : ℕ := (((39268272420 * 1152921504606846976 + 658807820489996515) * 1152921504606846976 + 640511947003803874) * 1152921504606846976 + 622211605660571745)

def input0 : W := ⟨31, 1073741823, ((3148803 * 1152921504606846976 + 3381001479785475) * 1152921504606846976 + 3381001479785475), 1070593020, ((3148803 * 1152921504606846976 + 3381001479785475) * 1152921504606846976 + 3381002547229692), (((266240 * 1152921504606846976 + 4467856769024) * 1152921504606846976 + 0) * 1152921504606846976 + 64), 0, (((266240 * 1152921504606846976 + 4467856769024) * 1152921504606846976 + 0) * 1152921504606846976 + 64)⟩

def input1 : W := ⟨992, 1125898833100800, ((29388828 * 1152921504606846976 + 31556013811331100) * 1152921504606846976 + 31556013811331100), 1095082442752000, ((29388828 * 1152921504606846976 + 31556013811331100) * 1152921504606846976 + 32620279863734300), (((64 * 1152921504606846976 + 4160) * 1152921504606846976 + 64) * 1152921504606846976 + 4398046511104), 0, (((64 * 1152921504606846976 + 4160) * 1152921504606846976 + 64) * 1152921504606846976 + 4398046511104)⟩

def input2 : W := ⟨31744, (1073741823 * 1152921504606846976 + 1151795604700004352), ((33587232 * 1152921504606846976 + 36064015784378400) * 1152921504606846976 + 36064015784378400), (1040154591 * 1152921504606846976 + 1115766807681040384), ((33587232 * 1152921504606846976 + 36064016790945759) * 1152921504606846976 + 1115802026446454816), (((1090785345 * 1152921504606846976 + 18295873486192641) * 1152921504606846976 + 18300271532703808) * 1152921504606846976 + 16777217), 0, (((1090785345 * 1152921504606846976 + 18295873486192641) * 1152921504606846976 + 18300271532703808) * 1152921504606846976 + 16777217)⟩

def input3 : W := ⟨1015808, (1152921503533105152 * 1152921504606846976 + 0), ((201523392 * 1152921504606846976 + 216384094706270400) * 1152921504606846976 + 216384094706270400), (936537409028358144 * 1152921504606846976 + 0), ((201523392 * 1152921504606846976 + 936537409229881536) * 1152921504606846976 + 216384094706270400), (((1 * 1152921504606846976 + 0) * 1152921504606846976 + 69793218560) * 1152921504606846976 + 68719476736), 0, (((1 * 1152921504606846976 + 0) * 1152921504606846976 + 69793218560) * 1152921504606846976 + 68719476736)⟩

def input4 : W := ⟨32505856, ((1073741823 * 1152921504606846976 + 0) * 1152921504606846976 + 0), ((806093568 * 1152921504606846976 + 865536378825081600) * 1152921504606846976 + 865536378825081600), ((267648255 * 1152921504606846976 + 0) * 1152921504606846976 + 0), ((267648255 * 1152921504606846976 + 865536378825081600) * 1152921504606846976 + 865536378825081600), ((18295873486192640 * 1152921504606846976 + 17039360) * 1152921504606846976 + 1073741824), 0, ((18295873486192640 * 1152921504606846976 + 17039360) * 1152921504606846976 + 1073741824)⟩

def input5 : W := ⟨1082401, ((1023 * 1152921504606846976 + 1098437885952) * 1152921504606846976 + 1151795604700005375), ((4198404 * 1152921504606846976 + 4508001973047300) * 1152921504606846976 + 4508001973047300), ((1019 * 1152921504606846976 + 1094142918656) * 1152921504606846976 + 1147292005072634875), ((4199419 * 1152921504606846976 + 4509091820998660) * 1152921504606846976 + 1147296407418311675), (((1090781249 * 1152921504606846976 + 18018796555997184) * 1152921504606846976 + 68736258048) * 1152921504606846976 + 17039360), 0, (((1090781249 * 1152921504606846976 + 18018796555997184) * 1152921504606846976 + 68736258048) * 1152921504606846976 + 17039360)⟩

def input6 : W := ⟨2164802, (1124800395215871 * 1152921504606846976 + 1047552), ((277094664 * 1152921504606846976 + 297528130221121800) * 1152921504606846976 + 297528130221121800), (834529325482743 * 1152921504606846976 + 777216), ((277094664 * 1152921504606846976 + 298072388476871415) * 1152921504606846976 + 297528130221628680), ((281543696187457 * 1152921504606846976 + 1074003968) * 1152921504606846976 + 4096), 0, ((281543696187457 * 1152921504606846976 + 1074003968) * 1152921504606846976 + 4096)⟩

def input7 : W := ⟨4329604, ((1047552 * 1152921504606846976 + 1047552) * 1152921504606846976 + 1098437885952), ((68224065 * 1152921504606846976 + 73255032062018625) * 1152921504606846976 + 73255032062018625), ((980992 * 1152921504606846976 + 980992) * 1152921504606846976 + 1028644667392), ((69138497 * 1152921504606846976 + 73255032062933057) * 1152921504606846976 + 73255990913467457), ((1073741824 * 1152921504606846976 + 18014398509481985) * 1152921504606846976 + 0), 0, ((1073741824 * 1152921504606846976 + 18014398509481985) * 1152921504606846976 + 0)⟩

def input8 : W := ⟨8659208, (1072693248 * 1152921504606846976 + 1124801467908096), ((671744640 * 1152921504606846976 + 721280315687568000) * 1152921504606846976 + 721280315687568000), (401604608 * 1152921504606846976 + 421113355042816), ((671744640 * 1152921504606846976 + 721280315418083968) * 1152921504606846976 + 720997740929745536), (((1073741824 * 1152921504606846976 + 16777216) * 1152921504606846976 + 281474976710656) * 1152921504606846976 + 18014398509481984), 0, (((1073741824 * 1152921504606846976 + 16777216) * 1152921504606846976 + 281474976710656) * 1152921504606846976 + 18014398509481984)⟩

def input9 : W := ⟨17318416, ((1072693248 * 1152921504606846976 + 1151795604700004352) * 1152921504606846976 + 0), ((52480050 * 1152921504606846976 + 56350024663091250) * 1152921504606846976 + 56350024663091250), ((1020264448 * 1152921504606846976 + 1095500609357873152) * 1152921504606846976 + 0), ((1020315698 * 1152921504606846976 + 1095555638678833202) * 1152921504606846976 + 56350024663091250), (((16781312 * 1152921504606846976 + 262144) * 1152921504606846976 + 4398046515200) * 1152921504606846976 + 281474976710656), 0, (((16781312 * 1152921504606846976 + 262144) * 1152921504606846976 + 4398046515200) * 1152921504606846976 + 281474976710656)⟩

def state0 : St := ⟨0, (((36012697697 * 1152921504606846976 + 622207137804327009) * 1152921504606846976 + 603915662381426785) * 1152921504606846976 + 604192740351281184), [input0, input1, input2, input3, input5, input6, input7, input8]⟩

def state1 : St := ⟨0, (((36012697698 * 1152921504606846976 + 603911264318134369) * 1152921504606846976 + 603915732157605985) * 1152921504606846976 + 604192807997016096), [input0, input1, input2, input4, input5, input6, input7, input8]⟩

def state2 : St := ⟨0, (((37103483042 * 1152921504606846976 + 622207137804327010) * 1152921504606846976 + 622215933897091233) * 1152921504606846976 + 604192739294316577), [input0, input1, input3, input4, input5, input6, input7, input8]⟩

def state3 : St := ⟨0, (((36012697761 * 1152921504606846976 + 603911264318138529) * 1152921504606846976 + 603915662364387489) * 1152921504606846976 + 604197137324050464), [input0, input2, input3, input4, input5, input6, input7, input8]⟩

def state4 : St := ⟨0, (((36012963937 * 1152921504606846976 + 603915732174903393) * 1152921504606846976 + 603915662364387425) * 1152921504606846976 + 604192739277539424), [input1, input2, input3, input4, input5, input6, input7, input8]⟩

def state5 : St := ⟨0, (((36012697697 * 1152921504606846976 + 603911264318134369) * 1152921504606846976 + 603915662364387425) * 1152921504606846976 + 604192739277539360), [input0, input1, input2, input3, input4, input5, input6, input7, input8]⟩

def state6 : St := ⟨0, (((37069658209 * 1152921504606846976 + 622207137820842081) * 1152921504606846976 + 604192739311622241) * 1152921504606846976 + 621925663884052512), [input0, input1, input2, input3, input5, input6, input7, input9]⟩

def state7 : St := ⟨0, (((37069658210 * 1152921504606846976 + 603911264334649441) * 1152921504606846976 + 604192809087801441) * 1152921504606846976 + 621925731529787424), [input0, input1, input2, input4, input5, input6, input7, input9]⟩

def state8 : St := ⟨0, (((38160443554 * 1152921504606846976 + 622207137820842082) * 1152921504606846976 + 622493010827286689) * 1152921504606846976 + 621925662827087905), [input0, input1, input3, input4, input5, input6, input7, input9]⟩

def state9 : St := ⟨0, (((37069658273 * 1152921504606846976 + 603911264334653601) * 1152921504606846976 + 604192739294582945) * 1152921504606846976 + 621930060856821792), [input0, input2, input3, input4, input5, input6, input7, input9]⟩

def state10 : St := ⟨0, (((37069924449 * 1152921504606846976 + 603915732191418465) * 1152921504606846976 + 604192739294582881) * 1152921504606846976 + 621925662810310752), [input1, input2, input3, input4, input5, input6, input7, input9]⟩

def state11 : St := ⟨0, (((37069658209 * 1152921504606846976 + 603911264334649441) * 1152921504606846976 + 604192739294582881) * 1152921504606846976 + 621925662810310688), [input0, input1, input2, input3, input4, input5, input6, input7, input9]⟩

def state12 : St := ⟨0, (((35995916385 * 1152921504606846976 + 622207138877806689) * 1152921504606846976 + 621925662844393570) * 1152921504606846976 + 603911265374570528), [input0, input1, input2, input3, input5, input6, input8, input9]⟩

def state13 : St := ⟨0, (((35995916386 * 1152921504606846976 + 603911265391614049) * 1152921504606846976 + 621925732620572770) * 1152921504606846976 + 603911333020305440), [input0, input1, input2, input4, input5, input6, input8, input9]⟩

def state14 : St := ⟨0, (((37086701730 * 1152921504606846976 + 622207138877806690) * 1152921504606846976 + 640225934360058018) * 1152921504606846976 + 603911264317605921), [input0, input1, input3, input4, input5, input6, input8, input9]⟩

def state15 : St := ⟨0, (((35995916449 * 1152921504606846976 + 603911265391618209) * 1152921504606846976 + 621925662827354274) * 1152921504606846976 + 603915662347339808), [input0, input2, input3, input4, input5, input6, input8, input9]⟩

def state16 : St := ⟨0, (((35996182625 * 1152921504606846976 + 603915733248383073) * 1152921504606846976 + 621925662827354210) * 1152921504606846976 + 603911264300828768), [input1, input2, input3, input4, input5, input6, input8, input9]⟩

def state17 : St := ⟨0, (((35995916385 * 1152921504606846976 + 603911265391614049) * 1152921504606846976 + 621925662827354210) * 1152921504606846976 + 603911264300828704), [input0, input1, input2, input3, input4, input5, input6, input8, input9]⟩

def state18 : St := ⟨0, (((35995916385 * 1152921504606846976 + 622488681500252322) * 1152921504606846976 + 603911265408915553) * 1152921504606846976 + 603911265374574624), [input0, input1, input2, input3, input5, input7, input8, input9]⟩

def state19 : St := ⟨0, (((35995916386 * 1152921504606846976 + 604192808014059682) * 1152921504606846976 + 603911335185094753) * 1152921504606846976 + 603911333020309536), [input0, input1, input2, input4, input5, input7, input8, input9]⟩

def state20 : St := ⟨0, (((37086701730 * 1152921504606846976 + 622488681500252323) * 1152921504606846976 + 622211536924580001) * 1152921504606846976 + 603911264317610017), [input0, input1, input3, input4, input5, input7, input8, input9]⟩

def state21 : St := ⟨0, (((35995916449 * 1152921504606846976 + 604192808014063842) * 1152921504606846976 + 603911265391876257) * 1152921504606846976 + 603915662347343904), [input0, input2, input3, input4, input5, input7, input8, input9]⟩

def state22 : St := ⟨0, (((35996182625 * 1152921504606846976 + 604197275870828706) * 1152921504606846976 + 603911265391876193) * 1152921504606846976 + 603911264300832864), [input1, input2, input3, input4, input5, input7, input8, input9]⟩

def state23 : St := ⟨0, (((35995916385 * 1152921504606846976 + 604192808014059682) * 1152921504606846976 + 603911265391876193) * 1152921504606846976 + 603911264300832800), [input0, input1, input2, input3, input4, input5, input7, input8, input9]⟩

def state24 : St := ⟨0, (((37086697634 * 1152921504606846976 + 640225934360062049) * 1152921504606846976 + 603911333071169633) * 1152921504606846976 + 603911265391609888), [input0, input1, input2, input3, input6, input7, input8, input9]⟩

def state25 : St := ⟨0, (((37086697635 * 1152921504606846976 + 621930060873869409) * 1152921504606846976 + 603911402847348833) * 1152921504606846976 + 603911333037344800), [input0, input1, input2, input4, input6, input7, input8, input9]⟩

def state26 : St := ⟨0, (((38177482979 * 1152921504606846976 + 640225934360062050) * 1152921504606846976 + 622211604586834081) * 1152921504606846976 + 603911264334645281), [input0, input1, input3, input4, input6, input7, input8, input9]⟩

def state27 : St := ⟨0, (((37086697698 * 1152921504606846976 + 621930060873873569) * 1152921504606846976 + 603911333054130337) * 1152921504606846976 + 603915662364379168), [input0, input2, input3, input4, input6, input7, input8, input9]⟩

def state28 : St := ⟨0, (((37086963874 * 1152921504606846976 + 621934528730638433) * 1152921504606846976 + 603911333054130273) * 1152921504606846976 + 603911264317868128), [input1, input2, input3, input4, input6, input7, input8, input9]⟩

def state29 : St := ⟨0, (((37086697634 * 1152921504606846976 + 621930060873869409) * 1152921504606846976 + 603911333054130273) * 1152921504606846976 + 603911264317868064), [input0, input1, input2, input3, input4, input6, input7, input8, input9]⟩

def state30 : St := ⟨0, (((35995916385 * 1152921504606846976 + 622207137804064865) * 1152921504606846976 + 603911264334911585) * 1152921504606846976 + 603911265374570528), [input0, input1, input2, input3, input5, input6, input7, input8, input9]⟩

def state31 : St := ⟨0, (((35995916386 * 1152921504606846976 + 603911264317872225) * 1152921504606846976 + 603911334111090785) * 1152921504606846976 + 603911333020305440), [input0, input1, input2, input4, input5, input6, input7, input8, input9]⟩

def state32 : St := ⟨0, (((37086701730 * 1152921504606846976 + 622207137804064866) * 1152921504606846976 + 622211535850576033) * 1152921504606846976 + 603911264317605921), [input0, input1, input3, input4, input5, input6, input7, input8, input9]⟩

def state33 : St := ⟨0, (((35995916449 * 1152921504606846976 + 603911264317876385) * 1152921504606846976 + 603911264317872289) * 1152921504606846976 + 603915662347339808), [input0, input2, input3, input4, input5, input6, input7, input8, input9]⟩

def state34 : St := ⟨0, (((35996182625 * 1152921504606846976 + 603915732174641249) * 1152921504606846976 + 603911264317872225) * 1152921504606846976 + 603911264300828768), [input1, input2, input3, input4, input5, input6, input7, input8, input9]⟩

def state35 : St := ⟨0, (((35995916385 * 1152921504606846976 + 603911264317872225) * 1152921504606846976 + 603911264317872225) * 1152921504606846976 + 603911264300828704), [input0, input1, input2, input3, input4, input5, input6, input7, input8, input9]⟩

def expected : List St := [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35]

def generated : List St := ((laneWords CELL_FULL lanes).sublists.filter (okRoot (pairMask CELL_FULL) (packedGuard lanes.length) (packedBInit 12 lanes) 12)).map (fun l => ⟨0, packedBInit 12 lanes - sumC l, l⟩)

def pass (s : St) : Bool := !noptF 33554431 22658443 10895988 bits guard 12 s.ls s.pz s.ws

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem layout : generated = expected := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem toEnumeration (h : expected.all pass = true) : nonePass CELL_FULL 12 lanes = true := by
  change generated.all pass = true
  rw [layout]
  exact h

end PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen

namespace PEqualNP.Outside.V_meta_123966__k13.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[
  ⟨.or, [8, 0]⟩,
  ⟨.or, [7, 10]⟩,
  ⟨.and, [1, 11]⟩,
  ⟨.or, [2, 11]⟩,
  ⟨.or, [9, 3]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.or, [6, 10]⟩,
  ⟨.and, [16, 17]⟩,
  ⟨.or, [15, 18]⟩,
  ⟨.or, [1, 19]⟩,
  ⟨.not, [20]⟩,
  ⟨.or, [12, 21]⟩
], 22⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem upper13 : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C := ⟨wit, wit_basis, wit_back, wit_size, wit_rep⟩

end PEqualNP.Outside.V_meta_123966__k13.Upper

namespace PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen

def perm15139278 : Fin 25 → Fin 25 := permIndex [13, 3, 23, 8, 18, 12, 2, 22, 7, 17, 10, 0, 20, 5, 15, 11, 1, 21, 6, 16, 14, 4, 24, 9, 19]
def inv15139278 : Fin 25 → Fin 25 := permIndex [11, 16, 6, 1, 21, 13, 18, 8, 3, 23, 10, 15, 5, 0, 20, 14, 19, 9, 4, 24, 12, 17, 7, 2, 22]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj15139278 : SubRefute 15139278 7 :=
  transferLower (M := 15139278) (M' := 984030) (k := 7) (k' := 7)
    (target := TARGET_FULL &&& 15139278) (target' := TARGET_FULL &&& 984030)
    perm15139278 inv15139278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref984030


def perm980925 : Fin 25 → Fin 25 := permIndex [12, 7, 17, 22, 2, 14, 9, 19, 24, 4, 11, 6, 16, 21, 1, 13, 8, 18, 23, 3, 10, 5, 15, 20, 0]
def inv980925 : Fin 25 → Fin 25 := permIndex [24, 14, 4, 19, 9, 21, 11, 1, 16, 6, 20, 10, 0, 15, 5, 22, 12, 2, 17, 7, 23, 13, 3, 18, 8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj980925 : SubRefute 980925 8 :=
  transferLower (M := 980925) (M' := 24871671) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 980925) (target' := TARGET_FULL &&& 24871671)
    perm980925 inv980925 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref24871671


def perm1014750 : Fin 25 → Fin 25 := permIndex [12, 7, 17, 22, 2, 14, 9, 19, 24, 4, 10, 5, 15, 20, 0, 13, 8, 18, 23, 3, 11, 6, 16, 21, 1]
def inv1014750 : Fin 25 → Fin 25 := permIndex [14, 24, 4, 19, 9, 11, 21, 1, 16, 6, 10, 20, 0, 15, 5, 12, 22, 2, 17, 7, 13, 23, 3, 18, 8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj1014750 : SubRefute 1014750 8 :=
  transferLower (M := 1014750) (M' := 24871671) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 1014750) (target' := TARGET_FULL &&& 24871671)
    perm1014750 inv1014750 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref24871671


def perm15153614 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 10, 0, 20, 15, 5, 14, 4, 24, 19, 9, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv15153614 : Fin 25 → Fin 25 := permIndex [6, 1, 21, 16, 11, 9, 4, 24, 19, 14, 5, 0, 20, 15, 10, 8, 3, 23, 18, 13, 7, 2, 22, 17, 12]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj15153614 : SubRefute 15153614 8 :=
  transferLower (M := 15153614) (M' := 33521695) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 15153614) (target' := TARGET_FULL &&& 33521695)
    perm15153614 inv15153614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref33521695


def perm16220655 : Fin 25 → Fin 25 := permIndex [20, 24, 23, 22, 21, 5, 9, 8, 7, 6, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 0, 4, 3, 2, 1]
def inv16220655 : Fin 25 → Fin 25 := permIndex [20, 24, 23, 22, 21, 5, 9, 8, 7, 6, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 0, 4, 3, 2, 1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj16220655 : SubRefute 16220655 8 :=
  transferLower (M := 16220655) (M' := 31359933) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 16220655) (target' := TARGET_FULL &&& 31359933)
    perm16220655 inv16220655 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref31359933


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj16236000 : SubRefute 16236000 8 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj24895200 : SubRefute 24895200 8 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)


def perm29224800 : Fin 25 → Fin 25 := permIndex [20, 24, 23, 22, 21, 5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 15, 19, 18, 17, 16, 10, 14, 13, 12, 11]
def inv29224800 : Fin 25 → Fin 25 := permIndex [10, 14, 13, 12, 11, 5, 9, 8, 7, 6, 20, 24, 23, 22, 21, 15, 19, 18, 17, 16, 0, 4, 3, 2, 1]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj29224800 : SubRefute 29224800 8 :=
  transferLower (M := 29224800) (M' := 24871671) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 29224800) (target' := TARGET_FULL &&& 24871671)
    perm29224800 inv29224800 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref24871671


def perm30439357 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv30439357 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj30439357 : SubRefute 30439357 8 :=
  transferLower (M := 30439357) (M' := 24895200) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 30439357) (target' := TARGET_FULL &&& 24895200)
    perm30439357 inv30439357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl proj24895200


def perm31388701 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv31388701 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj31388701 : SubRefute 31388701 8 :=
  transferLower (M := 31388701) (M' := 16236000) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 31388701) (target' := TARGET_FULL &&& 16236000)
    perm31388701 inv31388701 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl proj16236000


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj31389600 : SubRefute 31389600 8 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)


def perm31488990 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv31488990 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj31488990 : SubRefute 31488990 8 :=
  transferLower (M := 31488990) (M' := 24871671) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 31488990) (target' := TARGET_FULL &&& 24871671)
    perm31488990 inv31488990 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref24871671


def perm32471070 : Fin 25 → Fin 25 := permIndex [16, 15, 17, 19, 18, 21, 20, 22, 24, 23, 6, 5, 7, 9, 8, 1, 0, 2, 4, 3, 11, 10, 12, 14, 13]
def inv32471070 : Fin 25 → Fin 25 := permIndex [16, 15, 17, 19, 18, 11, 10, 12, 14, 13, 21, 20, 22, 24, 23, 1, 0, 2, 4, 3, 6, 5, 7, 9, 8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj32471070 : SubRefute 32471070 8 :=
  transferLower (M := 32471070) (M' := 31359933) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 32471070) (target' := TARGET_FULL &&& 31359933)
    perm32471070 inv32471070 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref31359933


def perm32472000 : Fin 25 → Fin 25 := permIndex [22, 20, 21, 24, 23, 17, 15, 16, 19, 18, 2, 0, 1, 4, 3, 7, 5, 6, 9, 8, 12, 10, 11, 14, 13]
def inv32472000 : Fin 25 → Fin 25 := permIndex [11, 12, 10, 14, 13, 16, 17, 15, 19, 18, 21, 22, 20, 24, 23, 6, 7, 5, 9, 8, 1, 2, 0, 4, 3]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj32472000 : SubRefute 32472000 8 :=
  transferLower (M := 32472000) (M' := 31359933) (k := 8) (k' := 8)
    (target := TARGET_FULL &&& 32472000) (target' := TARGET_FULL &&& 31359933)
    perm32472000 inv32472000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref31359933


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj507375 : SubRefute 507375 7 :=
  certifyMask (ls := []) (by decide +kernel) ball_nil (by decide +kernel)


def m1048575Lanes : List (ℕ × ℕ) := [(1014750,9),(980925,9),(951229,8),(507375,8)]
def m1048575Roots : List St := ((laneWords 1048575 m1048575Lanes).sublists.filter (okRoot (pairMask 1048575) (packedGuard m1048575Lanes.length) (packedBInit 9 m1048575Lanes) 9)).map (fun l => ⟨0,packedBInit 9 m1048575Lanes - sumC l,l⟩)
def m1048575Check (s : St) := !noptF 1048575 (TARGET_FULL &&& 1048575) (1048575 ^^^ (TARGET_FULL &&& 1048575)) (pairMask 1048575) (packedGuard m1048575Lanes.length) 9 s.ls s.pz s.ws
def m1048575At (i : ℕ) := m1048575Roots.getD i ⟨0,0,[]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575Ok0 : m1048575Check (m1048575At 0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575Ok1 : m1048575Check (m1048575At 1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575Ok2 : m1048575Check (m1048575At 2) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575Ok3 : m1048575Check (m1048575At 3) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575Ok4 : m1048575Check (m1048575At 4) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem m1048575All : nonePass 1048575 9 m1048575Lanes = true := by
  change m1048575Roots.all m1048575Check = true
  have h : m1048575Roots = [m1048575At 0, m1048575At 1, m1048575At 2, m1048575At 3, m1048575At 4] := by rfl
  rw [h]
  simp only [List.all_cons, List.all_nil, m1048575Ok0, m1048575Ok1, m1048575Ok2, m1048575Ok3, m1048575Ok4, Bool.and_self]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj1048575 : SubRefute 1048575 9 :=
  certifyMask (ls := [(1014750, 9), (980925, 9), (951229, 8), (507375, 8)]) (by decide +kernel) (ball_cons proj1014750 (ball_cons proj980925 (ball_cons ref951229 (ball_cons proj507375 ball_nil)))) m1048575All

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj16236015 : SubRefute 16236015 9 :=
  certifyMask (ls := [(15153614, 9), (16220655, 9)]) (by decide +kernel) (ball_cons proj15153614 (ball_cons proj16220655 ball_nil)) (by decide +kernel)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj24895223 : SubRefute 24895223 9 :=
  certifyMask (ls := [(24871671, 9), (24895200, 9)]) (by decide +kernel) (ball_cons ref24871671 (ball_cons proj24895200 ball_nil)) (by decide +kernel)


def perm29224827 : Fin 25 → Fin 25 := permIndex [1, 11, 21, 16, 6, 4, 14, 24, 19, 9, 0, 10, 20, 15, 5, 3, 13, 23, 18, 8, 2, 12, 22, 17, 7]
def inv29224827 : Fin 25 → Fin 25 := permIndex [10, 0, 20, 15, 5, 14, 4, 24, 19, 9, 11, 1, 21, 16, 6, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj29224827 : SubRefute 29224827 9 :=
  transferLower (M := 29224827) (M' := 1048575) (k := 9) (k' := 9)
    (target := TARGET_FULL &&& 29224827) (target' := TARGET_FULL &&& 1048575)
    perm29224827 inv29224827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl proj1048575


def perm32538623 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv32538623 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj32538623 : SubRefute 32538623 9 :=
  transferLower (M := 32538623) (M' := 24895223) (k := 9) (k' := 9)
    (target := TARGET_FULL &&& 32538623) (target' := TARGET_FULL &&& 24895223)
    perm32538623 inv32538623 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl proj24895223


def perm33553439 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv33553439 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj33553439 : SubRefute 33553439 9 :=
  transferLower (M := 33553439) (M' := 16236015) (k := 9) (k' := 9)
    (target := TARGET_FULL &&& 33553439) (target' := TARGET_FULL &&& 16236015)
    perm33553439 inv33553439 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl proj16236015


def perm31389629 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
def inv31389629 : Fin 25 → Fin 25 := permIndex [11, 1, 21, 16, 6, 14, 4, 24, 19, 9, 10, 0, 20, 15, 5, 13, 3, 23, 18, 8, 12, 2, 22, 17, 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj31389629 : SubRefute 31389629 10 :=
  transferLower (M := 31389629) (M' := 33554400) (k := 10) (k' := 10)
    (target := TARGET_FULL &&& 31389629) (target' := TARGET_FULL &&& 33554400)
    perm31389629 inv31389629 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref33554400


def perm32472030 : Fin 25 → Fin 25 := permIndex [12, 7, 17, 22, 2, 14, 9, 19, 24, 4, 10, 5, 15, 20, 0, 13, 8, 18, 23, 3, 11, 6, 16, 21, 1]
def inv32472030 : Fin 25 → Fin 25 := permIndex [14, 24, 4, 19, 9, 11, 21, 1, 16, 6, 10, 20, 0, 15, 5, 12, 22, 2, 17, 7, 13, 23, 3, 18, 8]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem proj32472030 : SubRefute 32472030 10 :=
  transferLower (M := 32472030) (M' := 33522687) (k := 10) (k' := 10)
    (target := TARGET_FULL &&& 32472030) (target' := TARGET_FULL &&& 33522687)
    perm32472030 inv32472030 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) le_rfl ref33522687


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem laneFacts : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) :=
  (ball_cons ref33522687 (ball_cons ref33554400 (ball_cons proj31389629 (ball_cons proj32472030 (ball_cons ref32441310 (ball_cons proj1048575 (ball_cons proj32538623 (ball_cons proj33553439 (ball_cons proj16236015 (ball_cons proj24895223 (ball_cons proj29224827 (ball_cons ref33521695 (ball_cons proj15153614 (ball_cons proj980925 (ball_cons proj1014750 (ball_cons proj30439357 (ball_cons proj31488990 (ball_cons proj16220655 (ball_cons ref24871671 (ball_cons ref29197179 (ball_cons ref31359933 (ball_cons proj31388701 (ball_cons proj32471070 (ball_cons proj16236000 (ball_cons proj24895200 (ball_cons proj29224800 (ball_cons proj31389600 (ball_cons proj32472000 (ball_cons ref951229 (ball_cons ref984030 (ball_cons ref31458270 (ball_cons ref32440350 (ball_cons ref16220640 (ball_cons ref32441280 (ball_cons proj15139278 (ball_cons ref23790294 ball_nil))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem refuteAll (h : expected.all pass = true) : SubRefute CELL_FULL 12 :=
  certifyMask (ls := lanes) (by decide +kernel) laneFacts (toEnumeration h)

theorem belowThirteen (h : SubRefute CELL_FULL 12) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (22658443 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact h hb



theorem exactIf (h : expected.all pass = true) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123966__k13.Upper.upper13, ?_⟩
  intro C fan _ rep
  by_contra! small
  exact belowThirteen (refuteAll h) C fan (by omega) rep


def below (k : ℕ) (s : St) : Bool :=
  !noptF 33554431 22658443 10895988 bits guard k s.ls s.pz s.ws

def nextStates (k : ℕ) (s : St) := kidsL 33554431 bits guard k s

theorem joinParts {s : List St} {k i n : ℕ}
    (block : ((s.drop i).take n).all (below k) = true)
    (rest : (s.drop (i + n)).all (below k) = true) :
    (s.drop i).all (below k) = true := by
  have h := List.take_append_drop n (s.drop i)
  have step : (((s.drop i).take n) ++ (s.drop i).drop n).all (below k) = true := by
    rw [List.all_append, block, List.drop_drop]
    simpa [Nat.add_comm] using rest
  rw [h] at step
  exact step

theorem closeParent {s : St} {k : ℕ}
    (h : (nextStates (k+2) s).all (below (k+2)) = true)
    (g : isGoalW 22658443 s.ws = false) : below (k+3) s = true := by
  have good : ([s] : List St).all (fun z => !isGoalW 22658443 z.ws) = true := by simp [g]
  have children : (([s] : List St).flatMap (kidsL 33554431 bits guard (k+2))).all
      (fun z => !noptF 33554431 22658443 10895988 bits guard (k+2) z.ls z.pz z.ws) = true := by
    simpa [nextStates, below] using h
  have done := expand_refute 33554431 22658443 10895988 bits guard k [s] good children
  simpa [below] using done

theorem fromOne {k i : ℕ} {l : List St} {d : St}
    (h : below k (l.getD i d) = true) : ((l.drop i).take 1).all (below k) = true := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons v t => simpa [List.getD] using h
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons v t =>
      apply ih (l := t)
      simpa [List.getD] using h


theorem chunk (n : ℕ) {s : List St} {k i : ℕ}
    (rest : (s.drop (i + n)).all (below k) = true)
    (part : ((s.drop i).take n).all (below k) = true := by decide +kernel) :
    (s.drop i).all (below k) = true := joinParts part rest

theorem allChunks (s : List St) (k : ℕ) (h : (s.drop 0).all (below k) = true) :
    s.all (below k) = true := h

theorem childChunk {s : List St} {k i : ℕ}
    (child : below k (s.getD i state0) = true)
    (rest : (s.drop (i + 1)).all (below k) = true) :
    (s.drop i).all (below k) = true :=
  joinParts (fromOne (d := state0) child) rest

theorem closeChunks (k : ℕ) {s : St}
    (children : ((nextStates (k+2) s).drop 0).all (below (k+2)) = true)
    (miss : isGoalW 22658443 s.ws = false := by decide +kernel) :
    below (k+3) s = true := closeParent children miss


theorem twoSlices {s : List St} {k i : ℕ}
    (rest : (s.drop (i + 12)).all (below k) = true)
    (part0 : ((s.drop i).take 6).all (below k) = true := by decide +kernel)
    (part1 : ((s.drop (i + 6)).take 6).all (below k) = true := by decide +kernel)
    : (s.drop i).all (below k) = true :=
  (joinParts part0 (joinParts part1 rest))

theorem fourSlices {s : List St} {k i : ℕ}
    (rest : (s.drop (i + 24)).all (below k) = true)
    (part0 : ((s.drop i).take 6).all (below k) = true := by decide +kernel)
    (part1 : ((s.drop (i + 6)).take 6).all (below k) = true := by decide +kernel)
    (part2 : ((s.drop (i + 12)).take 6).all (below k) = true := by decide +kernel)
    (part3 : ((s.drop (i + 18)).take 6).all (below k) = true := by decide +kernel)
    : (s.drop i).all (below k) = true :=
  (joinParts part0 (joinParts part1 (joinParts part2 (joinParts part3 rest))))

theorem eightSlices {s : List St} {k i : ℕ}
    (rest : (s.drop (i + 48)).all (below k) = true)
    (part0 : ((s.drop i).take 6).all (below k) = true := by decide +kernel)
    (part1 : ((s.drop (i + 6)).take 6).all (below k) = true := by decide +kernel)
    (part2 : ((s.drop (i + 12)).take 6).all (below k) = true := by decide +kernel)
    (part3 : ((s.drop (i + 18)).take 6).all (below k) = true := by decide +kernel)
    (part4 : ((s.drop (i + 24)).take 6).all (below k) = true := by decide +kernel)
    (part5 : ((s.drop (i + 30)).take 6).all (below k) = true := by decide +kernel)
    (part6 : ((s.drop (i + 36)).take 6).all (below k) = true := by decide +kernel)
    (part7 : ((s.drop (i + 42)).take 6).all (below k) = true := by decide +kernel)
    : (s.drop i).all (below k) = true :=
  (joinParts part0 (joinParts part1 (joinParts part2 (joinParts part3 (joinParts part4 (joinParts part5 (joinParts part6 (joinParts part7 rest))))))))

theorem sixteenSlices {s : List St} {k i : ℕ}
    (rest : (s.drop (i + 96)).all (below k) = true)
    (part0 : ((s.drop i).take 6).all (below k) = true := by decide +kernel)
    (part1 : ((s.drop (i + 6)).take 6).all (below k) = true := by decide +kernel)
    (part2 : ((s.drop (i + 12)).take 6).all (below k) = true := by decide +kernel)
    (part3 : ((s.drop (i + 18)).take 6).all (below k) = true := by decide +kernel)
    (part4 : ((s.drop (i + 24)).take 6).all (below k) = true := by decide +kernel)
    (part5 : ((s.drop (i + 30)).take 6).all (below k) = true := by decide +kernel)
    (part6 : ((s.drop (i + 36)).take 6).all (below k) = true := by decide +kernel)
    (part7 : ((s.drop (i + 42)).take 6).all (below k) = true := by decide +kernel)
    (part8 : ((s.drop (i + 48)).take 6).all (below k) = true := by decide +kernel)
    (part9 : ((s.drop (i + 54)).take 6).all (below k) = true := by decide +kernel)
    (part10 : ((s.drop (i + 60)).take 6).all (below k) = true := by decide +kernel)
    (part11 : ((s.drop (i + 66)).take 6).all (below k) = true := by decide +kernel)
    (part12 : ((s.drop (i + 72)).take 6).all (below k) = true := by decide +kernel)
    (part13 : ((s.drop (i + 78)).take 6).all (below k) = true := by decide +kernel)
    (part14 : ((s.drop (i + 84)).take 6).all (below k) = true := by decide +kernel)
    (part15 : ((s.drop (i + 90)).take 6).all (below k) = true := by decide +kernel)
    : (s.drop i).all (below k) = true :=
  (joinParts part0 (joinParts part1 (joinParts part2 (joinParts part3 (joinParts part4 (joinParts part5 (joinParts part6 (joinParts part7 (joinParts part8 (joinParts part9 (joinParts part10 (joinParts part11 (joinParts part12 (joinParts part13 (joinParts part14 (joinParts part15 rest))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r0n0done : below 11 ((nextStates 11 state0).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r0n1done : below 11 ((nextStates 11 state0).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r0n14done : below 11 ((nextStates 11 state0).getD 14 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r0done : below 12 state0 = true :=
  closeChunks 9 (childChunk r0n0done (childChunk r0n1done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (childChunk r0n14done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1n0done : below 11 ((nextStates 11 state1).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1n4done : below 11 ((nextStates 11 state1).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1n9done : below 11 ((nextStates 11 state1).getD 9 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1done : below 12 state1 = true :=
  closeChunks 9 (childChunk r1n0done (chunk 1 (chunk 1 (chunk 1 (childChunk r1n4done (chunk 1 (chunk 2 (chunk 1 (childChunk r1n9done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n0done : below 11 ((nextStates 11 state2).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (fourSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n1done : below 11 ((nextStates 11 state2).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n3done : below 11 ((nextStates 11 state2).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n4done : below 11 ((nextStates 11 state2).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n5done : below 11 ((nextStates 11 state2).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n6done : below 11 ((nextStates 11 state2).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n10done : below 11 ((nextStates 11 state2).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n11done : below 11 ((nextStates 11 state2).getD 11 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n12done : below 11 ((nextStates 11 state2).getD 12 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n14done : below 11 ((nextStates 11 state2).getD 14 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n19done : below 11 ((nextStates 11 state2).getD 19 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 2 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n20done : below 11 ((nextStates 11 state2).getD 20 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n21n0done : below 10 ((nextStates 10 ((nextStates 11 state2).getD 21 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n21n4done : below 10 ((nextStates 10 ((nextStates 11 state2).getD 21 state0)).getD 4 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n21done : below 11 ((nextStates 11 state2).getD 21 state0) = true :=
  closeChunks 8 (childChunk r2n21n0done (chunk 2 (chunk 1 (childChunk r2n21n4done (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 1 (by decide +kernel)))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n22done : below 11 ((nextStates 11 state2).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n27done : below 11 ((nextStates 11 state2).getD 27 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n32done : below 11 ((nextStates 11 state2).getD 32 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n33done : below 11 ((nextStates 11 state2).getD 33 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n34done : below 11 ((nextStates 11 state2).getD 34 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2n35done : below 11 ((nextStates 11 state2).getD 35 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2done : below 12 state2 = true :=
  closeChunks 9 (childChunk r2n0done (childChunk r2n1done (chunk 1 (childChunk r2n3done (childChunk r2n4done (childChunk r2n5done (childChunk r2n6done (chunk 1 (chunk 2 (childChunk r2n10done (childChunk r2n11done (childChunk r2n12done (chunk 1 (childChunk r2n14done (chunk 1 (chunk 2 (chunk 1 (childChunk r2n19done (childChunk r2n20done (childChunk r2n21done (childChunk r2n22done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r2n27done (chunk 2 (chunk 2 (childChunk r2n32done (childChunk r2n33done (childChunk r2n34done (childChunk r2n35done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3n0done : below 11 ((nextStates 11 state3).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3n3done : below 11 ((nextStates 11 state3).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3n10done : below 11 ((nextStates 11 state3).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3n11done : below 11 ((nextStates 11 state3).getD 11 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3n20done : below 11 ((nextStates 11 state3).getD 20 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r3done : below 12 state3 = true :=
  closeChunks 9 (childChunk r3n0done (chunk 1 (chunk 1 (childChunk r3n3done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (childChunk r3n10done (childChunk r3n11done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r3n20done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n0done : below 11 ((nextStates 11 state4).getD 0 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n1done : below 11 ((nextStates 11 state4).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n2done : below 11 ((nextStates 11 state4).getD 2 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n3done : below 11 ((nextStates 11 state4).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n7done : below 11 ((nextStates 11 state4).getD 7 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n8done : below 11 ((nextStates 11 state4).getD 8 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n10done : below 11 ((nextStates 11 state4).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n12done : below 11 ((nextStates 11 state4).getD 12 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n14done : below 11 ((nextStates 11 state4).getD 14 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n18done : below 11 ((nextStates 11 state4).getD 18 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 1 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n19done : below 11 ((nextStates 11 state4).getD 19 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n20done : below 11 ((nextStates 11 state4).getD 20 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 5 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n21done : below 11 ((nextStates 11 state4).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n22done : below 11 ((nextStates 11 state4).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n32done : below 11 ((nextStates 11 state4).getD 32 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4n33done : below 11 ((nextStates 11 state4).getD 33 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r4done : below 12 state4 = true :=
  closeChunks 9 (childChunk r4n0done (childChunk r4n1done (childChunk r4n2done (childChunk r4n3done (chunk 1 (chunk 1 (chunk 1 (childChunk r4n7done (childChunk r4n8done (chunk 1 (childChunk r4n10done (chunk 1 (childChunk r4n12done (chunk 1 (childChunk r4n14done (chunk 1 (chunk 2 (childChunk r4n18done (childChunk r4n19done (childChunk r4n20done (childChunk r4n21done (childChunk r4n22done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (childChunk r4n32done (childChunk r4n33done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n1done : below 11 ((nextStates 11 state5).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n3done : below 11 ((nextStates 11 state5).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n13done : below 11 ((nextStates 11 state5).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n15done : below 11 ((nextStates 11 state5).getD 15 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n21done : below 11 ((nextStates 11 state5).getD 21 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n28done : below 11 ((nextStates 11 state5).getD 28 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5n30done : below 11 ((nextStates 11 state5).getD 30 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r5done : below 12 state5 = true :=
  closeChunks 9 (chunk 1 (childChunk r5n1done (chunk 1 (childChunk r5n3done (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (childChunk r5n13done (chunk 1 (childChunk r5n15done (chunk 1 (chunk 1 (chunk 2 (chunk 1 (childChunk r5n21done (chunk 2 (chunk 2 (chunk 2 (childChunk r5n28done (chunk 1 (childChunk r5n30done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6n0done : below 11 ((nextStates 11 state6).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6n1done : below 11 ((nextStates 11 state6).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6n2done : below 11 ((nextStates 11 state6).getD 2 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6n3done : below 11 ((nextStates 11 state6).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r6done : below 12 state6 = true :=
  closeChunks 9 (childChunk r6n0done (childChunk r6n1done (childChunk r6n2done (childChunk r6n3done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n0done : below 11 ((nextStates 11 state7).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n2n15done : below 10 ((nextStates 10 ((nextStates 11 state7).getD 2 state0)).getD 15 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n2done : below 11 ((nextStates 11 state7).getD 2 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 3 (childChunk r7n2n15done (chunk 2 (chunk 6 (chunk 5 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n3done : below 11 ((nextStates 11 state7).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n5done : below 11 ((nextStates 11 state7).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n13done : below 11 ((nextStates 11 state7).getD 13 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 3 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n14done : below 11 ((nextStates 11 state7).getD 14 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7n19done : below 11 ((nextStates 11 state7).getD 19 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r7done : below 12 state7 = true :=
  closeChunks 9 (childChunk r7n0done (chunk 1 (childChunk r7n2done (childChunk r7n3done (chunk 1 (childChunk r7n5done (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r7n13done (childChunk r7n14done (chunk 1 (chunk 2 (chunk 1 (childChunk r7n19done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n0done : below 11 ((nextStates 11 state8).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n1done : below 11 ((nextStates 11 state8).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n2done : below 11 ((nextStates 11 state8).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n3n1done : below 10 ((nextStates 10 ((nextStates 11 state8).getD 3 state0)).getD 1 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n3done : below 11 ((nextStates 11 state8).getD 3 state0) = true :=
  closeChunks 8 (chunk 1 (childChunk r8n3n1done (chunk 1 (chunk 1 (chunk 2 (chunk 6 (chunk 1 (chunk 2 (chunk 1 (chunk 2 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 2 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n4done : below 11 ((nextStates 11 state8).getD 4 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 1 (chunk 2 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (chunk 6 (chunk 1 (by decide +kernel)))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n5done : below 11 ((nextStates 11 state8).getD 5 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 2 (twoSlices (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n6done : below 11 ((nextStates 11 state8).getD 6 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n7done : below 11 ((nextStates 11 state8).getD 7 state0) = true :=
  closeChunks 8 (twoSlices (chunk 1 (chunk 1 (chunk 1 (chunk 3 (twoSlices (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n8done : below 11 ((nextStates 11 state8).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n12done : below 11 ((nextStates 11 state8).getD 12 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n16done : below 11 ((nextStates 11 state8).getD 16 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n21done : below 11 ((nextStates 11 state8).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n28done : below 11 ((nextStates 11 state8).getD 28 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n29done : below 11 ((nextStates 11 state8).getD 29 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8n31done : below 11 ((nextStates 11 state8).getD 31 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r8done : below 12 state8 = true :=
  closeChunks 9 (childChunk r8n0done (childChunk r8n1done (childChunk r8n2done (childChunk r8n3done (childChunk r8n4done (childChunk r8n5done (childChunk r8n6done (childChunk r8n7done (childChunk r8n8done (chunk 1 (chunk 2 (childChunk r8n12done (chunk 1 (chunk 1 (chunk 1 (childChunk r8n16done (chunk 1 (chunk 2 (chunk 1 (childChunk r8n21done (chunk 2 (chunk 2 (chunk 2 (childChunk r8n28done (childChunk r8n29done (chunk 1 (childChunk r8n31done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r9n0done : below 11 ((nextStates 11 state9).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r9n5done : below 11 ((nextStates 11 state9).getD 5 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r9n19done : below 11 ((nextStates 11 state9).getD 19 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r9done : below 12 state9 = true :=
  closeChunks 9 (childChunk r9n0done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r9n5done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r9n19done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n0done : below 11 ((nextStates 11 state10).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n1done : below 11 ((nextStates 11 state10).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n2done : below 11 ((nextStates 11 state10).getD 2 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n3done : below 11 ((nextStates 11 state10).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n9done : below 11 ((nextStates 11 state10).getD 9 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n13done : below 11 ((nextStates 11 state10).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n14done : below 11 ((nextStates 11 state10).getD 14 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n19done : below 11 ((nextStates 11 state10).getD 19 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10n27done : below 11 ((nextStates 11 state10).getD 27 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r10done : below 12 state10 = true :=
  closeChunks 9 (childChunk r10n0done (childChunk r10n1done (childChunk r10n2done (childChunk r10n3done (chunk 2 (chunk 1 (chunk 1 (chunk 1 (childChunk r10n9done (chunk 2 (chunk 1 (childChunk r10n13done (childChunk r10n14done (chunk 1 (chunk 2 (chunk 1 (childChunk r10n19done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (childChunk r10n27done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n0done : below 11 ((nextStates 11 state11).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n1done : below 11 ((nextStates 11 state11).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n3done : below 11 ((nextStates 11 state11).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 3 (chunk 1 (chunk 2 (fourSlices (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n4done : below 11 ((nextStates 11 state11).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n8done : below 11 ((nextStates 11 state11).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n9done : below 11 ((nextStates 11 state11).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n14done : below 11 ((nextStates 11 state11).getD 14 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n22done : below 11 ((nextStates 11 state11).getD 22 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 2 (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n23done : below 11 ((nextStates 11 state11).getD 23 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n24done : below 11 ((nextStates 11 state11).getD 24 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11n30done : below 11 ((nextStates 11 state11).getD 30 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r11done : below 12 state11 = true :=
  closeChunks 9 (childChunk r11n0done (childChunk r11n1done (chunk 1 (childChunk r11n3done (childChunk r11n4done (chunk 1 (chunk 1 (chunk 1 (childChunk r11n8done (childChunk r11n9done (chunk 2 (chunk 2 (childChunk r11n14done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (childChunk r11n22done (childChunk r11n23done (childChunk r11n24done (chunk 1 (chunk 2 (chunk 2 (childChunk r11n30done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r12n0done : below 11 ((nextStates 11 state12).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r12done : below 12 state12 = true :=
  closeChunks 9 (childChunk r12n0done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r13n0done : below 11 ((nextStates 11 state13).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r13n10done : below 11 ((nextStates 11 state13).getD 10 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r13n11done : below 11 ((nextStates 11 state13).getD 11 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r13done : below 12 state13 = true :=
  closeChunks 9 (childChunk r13n0done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (childChunk r13n10done (childChunk r13n11done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n0done : below 11 ((nextStates 11 state14).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n1done : below 11 ((nextStates 11 state14).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n2done : below 11 ((nextStates 11 state14).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n3done : below 11 ((nextStates 11 state14).getD 3 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n4done : below 11 ((nextStates 11 state14).getD 4 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n6done : below 11 ((nextStates 11 state14).getD 6 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n7done : below 11 ((nextStates 11 state14).getD 7 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n12done : below 11 ((nextStates 11 state14).getD 12 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 4 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n13done : below 11 ((nextStates 11 state14).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n14done : below 11 ((nextStates 11 state14).getD 14 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n16done : below 11 ((nextStates 11 state14).getD 16 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n21done : below 11 ((nextStates 11 state14).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n24done : below 11 ((nextStates 11 state14).getD 24 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n29done : below 11 ((nextStates 11 state14).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n31done : below 11 ((nextStates 11 state14).getD 31 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14n32done : below 11 ((nextStates 11 state14).getD 32 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r14done : below 12 state14 = true :=
  closeChunks 9 (childChunk r14n0done (childChunk r14n1done (childChunk r14n2done (childChunk r14n3done (childChunk r14n4done (chunk 1 (childChunk r14n6done (childChunk r14n7done (chunk 2 (chunk 2 (childChunk r14n12done (childChunk r14n13done (childChunk r14n14done (chunk 1 (childChunk r14n16done (chunk 1 (chunk 2 (chunk 1 (childChunk r14n21done (chunk 2 (childChunk r14n24done (chunk 1 (chunk 2 (chunk 1 (childChunk r14n29done (chunk 1 (childChunk r14n31done (childChunk r14n32done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15n0done : below 11 ((nextStates 11 state15).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15n2done : below 11 ((nextStates 11 state15).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15n7done : below 11 ((nextStates 11 state15).getD 7 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 4 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15n8done : below 11 ((nextStates 11 state15).getD 8 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15n22done : below 11 ((nextStates 11 state15).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r15done : below 12 state15 = true :=
  closeChunks 9 (childChunk r15n0done (chunk 1 (childChunk r15n2done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r15n7done (childChunk r15n8done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (childChunk r15n22done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n0done : below 11 ((nextStates 11 state16).getD 0 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n1done : below 11 ((nextStates 11 state16).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n2done : below 11 ((nextStates 11 state16).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n3done : below 11 ((nextStates 11 state16).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n7done : below 11 ((nextStates 11 state16).getD 7 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n8done : below 11 ((nextStates 11 state16).getD 8 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n9done : below 11 ((nextStates 11 state16).getD 9 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n11done : below 11 ((nextStates 11 state16).getD 11 state0) = true :=
  closeChunks 8 (twoSlices (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 6 (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n13done : below 11 ((nextStates 11 state16).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n15done : below 11 ((nextStates 11 state16).getD 15 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n16done : below 11 ((nextStates 11 state16).getD 16 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 1 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n17done : below 11 ((nextStates 11 state16).getD 17 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n18done : below 11 ((nextStates 11 state16).getD 18 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n19done : below 11 ((nextStates 11 state16).getD 19 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n23done : below 11 ((nextStates 11 state16).getD 23 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n31done : below 11 ((nextStates 11 state16).getD 31 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n32done : below 11 ((nextStates 11 state16).getD 32 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n33done : below 11 ((nextStates 11 state16).getD 33 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n34done : below 11 ((nextStates 11 state16).getD 34 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 2 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n35done : below 11 ((nextStates 11 state16).getD 35 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16n36done : below 11 ((nextStates 11 state16).getD 36 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r16done : below 12 state16 = true :=
  closeChunks 9 (childChunk r16n0done (childChunk r16n1done (childChunk r16n2done (childChunk r16n3done (chunk 2 (chunk 1 (childChunk r16n7done (childChunk r16n8done (childChunk r16n9done (chunk 1 (childChunk r16n11done (chunk 1 (childChunk r16n13done (chunk 1 (childChunk r16n15done (childChunk r16n16done (childChunk r16n17done (childChunk r16n18done (childChunk r16n19done (chunk 2 (chunk 1 (childChunk r16n23done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (childChunk r16n31done (childChunk r16n32done (childChunk r16n33done (childChunk r16n34done (childChunk r16n35done (childChunk r16n36done (chunk 1 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n0done : below 11 ((nextStates 11 state17).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n1done : below 11 ((nextStates 11 state17).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n13done : below 11 ((nextStates 11 state17).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n21done : below 11 ((nextStates 11 state17).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n22done : below 11 ((nextStates 11 state17).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n23done : below 11 ((nextStates 11 state17).getD 23 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17n29done : below 11 ((nextStates 11 state17).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r17done : below 12 state17 = true :=
  closeChunks 9 (childChunk r17n0done (childChunk r17n1done (chunk 1 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 1 (childChunk r17n13done (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r17n21done (childChunk r17n22done (childChunk r17n23done (chunk 2 (chunk 2 (chunk 1 (childChunk r17n29done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n0n10done : below 10 ((nextStates 10 ((nextStates 11 state18).getD 0 state0)).getD 10 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n0done : below 11 ((nextStates 11 state18).getD 0 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 1 (childChunk r18n0n10done (chunk 1 (chunk 3 (chunk 1 (chunk 2 (fourSlices (chunk 4 (by decide +kernel)))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n1done : below 11 ((nextStates 11 state18).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (fourSlices (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n2done : below 11 ((nextStates 11 state18).getD 2 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 1 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n3done : below 11 ((nextStates 11 state18).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 2 (fourSlices (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n4done : below 11 ((nextStates 11 state18).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n5done : below 11 ((nextStates 11 state18).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n6done : below 11 ((nextStates 11 state18).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n7done : below 11 ((nextStates 11 state18).getD 7 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (chunk 3 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n8done : below 11 ((nextStates 11 state18).getD 8 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n14done : below 11 ((nextStates 11 state18).getD 14 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n15done : below 11 ((nextStates 11 state18).getD 15 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n16done : below 11 ((nextStates 11 state18).getD 16 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n17done : below 11 ((nextStates 11 state18).getD 17 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n18done : below 11 ((nextStates 11 state18).getD 18 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18n26done : below 11 ((nextStates 11 state18).getD 26 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r18done : below 12 state18 = true :=
  closeChunks 9 (childChunk r18n0done (childChunk r18n1done (childChunk r18n2done (childChunk r18n3done (childChunk r18n4done (childChunk r18n5done (childChunk r18n6done (childChunk r18n7done (childChunk r18n8done (chunk 1 (chunk 2 (chunk 1 (chunk 1 (childChunk r18n14done (childChunk r18n15done (childChunk r18n16done (childChunk r18n17done (childChunk r18n18done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (childChunk r18n26done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n0done : below 11 ((nextStates 11 state19).getD 0 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (fourSlices (chunk 1 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n2done : below 11 ((nextStates 11 state19).getD 2 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (twoSlices (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n3done : below 11 ((nextStates 11 state19).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n4done : below 11 ((nextStates 11 state19).getD 4 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n8done : below 11 ((nextStates 11 state19).getD 8 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (chunk 2 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n14done : below 11 ((nextStates 11 state19).getD 14 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19n22done : below 11 ((nextStates 11 state19).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r19done : below 12 state19 = true :=
  closeChunks 9 (childChunk r19n0done (chunk 1 (childChunk r19n2done (childChunk r19n3done (childChunk r19n4done (chunk 1 (chunk 2 (childChunk r19n8done (chunk 1 (chunk 2 (chunk 2 (childChunk r19n14done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (childChunk r19n22done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n0done : below 11 ((nextStates 11 state20).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 5 (by decide +kernel)))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n1n6done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 1 state0)).getD 6 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n1done : below 11 ((nextStates 11 state20).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (childChunk r20n1n6done (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 1 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n2done : below 11 ((nextStates 11 state20).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n3n3done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 3 state0)).getD 3 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n3n16done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 3 state0)).getD 16 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n3n20done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 3 state0)).getD 20 state0) = true :=
  closeChunks 7 (fourSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n3done : below 11 ((nextStates 11 state20).getD 3 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (childChunk r20n3n3done (chunk 2 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 1 (childChunk r20n3n16done (chunk 1 (chunk 1 (chunk 1 (childChunk r20n3n20done (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 6 (chunk 3 (by decide +kernel)))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n4done : below 11 ((nextStates 11 state20).getD 4 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 3 (chunk 3 (chunk 6 (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n5done : below 11 ((nextStates 11 state20).getD 5 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n6done : below 11 ((nextStates 11 state20).getD 6 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n7done : below 11 ((nextStates 11 state20).getD 7 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n8n17done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 8 state0)).getD 17 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n8done : below 11 ((nextStates 11 state20).getD 8 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (childChunk r20n8n17done (fourSlices (chunk 2 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n9done : below 11 ((nextStates 11 state20).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n13done : below 11 ((nextStates 11 state20).getD 13 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (chunk 6 (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n14done : below 11 ((nextStates 11 state20).getD 14 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n15done : below 11 ((nextStates 11 state20).getD 15 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n16done : below 11 ((nextStates 11 state20).getD 16 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n18done : below 11 ((nextStates 11 state20).getD 18 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 4 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n20done : below 11 ((nextStates 11 state20).getD 20 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n25done : below 11 ((nextStates 11 state20).getD 25 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 2 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 5 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n26n0done : below 10 ((nextStates 10 ((nextStates 11 state20).getD 26 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n26done : below 11 ((nextStates 11 state20).getD 26 state0) = true :=
  closeChunks 8 (childChunk r20n26n0done (chunk 2 (chunk 3 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n27done : below 11 ((nextStates 11 state20).getD 27 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n28done : below 11 ((nextStates 11 state20).getD 28 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n29done : below 11 ((nextStates 11 state20).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n31done : below 11 ((nextStates 11 state20).getD 31 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n36done : below 11 ((nextStates 11 state20).getD 36 state0) = true :=
  closeChunks 8 (twoSlices (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n37done : below 11 ((nextStates 11 state20).getD 37 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (fourSlices (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n38done : below 11 ((nextStates 11 state20).getD 38 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n39done : below 11 ((nextStates 11 state20).getD 39 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n40done : below 11 ((nextStates 11 state20).getD 40 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n42done : below 11 ((nextStates 11 state20).getD 42 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n43done : below 11 ((nextStates 11 state20).getD 43 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20n50done : below 11 ((nextStates 11 state20).getD 50 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r20done : below 12 state20 = true :=
  closeChunks 9 (childChunk r20n0done (childChunk r20n1done (childChunk r20n2done (childChunk r20n3done (childChunk r20n4done (childChunk r20n5done (childChunk r20n6done (childChunk r20n7done (childChunk r20n8done (childChunk r20n9done (chunk 2 (chunk 1 (childChunk r20n13done (childChunk r20n14done (childChunk r20n15done (childChunk r20n16done (chunk 1 (childChunk r20n18done (chunk 1 (childChunk r20n20done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r20n25done (childChunk r20n26done (childChunk r20n27done (childChunk r20n28done (childChunk r20n29done (chunk 1 (childChunk r20n31done (chunk 1 (chunk 1 (chunk 2 (childChunk r20n36done (childChunk r20n37done (childChunk r20n38done (childChunk r20n39done (childChunk r20n40done (chunk 1 (childChunk r20n42done (childChunk r20n43done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (childChunk r20n50done (chunk 1 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n0done : below 11 ((nextStates 11 state21).getD 0 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (fourSlices (chunk 2 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n2done : below 11 ((nextStates 11 state21).getD 2 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n3done : below 11 ((nextStates 11 state21).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n4done : below 11 ((nextStates 11 state21).getD 4 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n5done : below 11 ((nextStates 11 state21).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n7done : below 11 ((nextStates 11 state21).getD 7 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n8done : below 11 ((nextStates 11 state21).getD 8 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n9done : below 11 ((nextStates 11 state21).getD 9 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n10done : below 11 ((nextStates 11 state21).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n15done : below 11 ((nextStates 11 state21).getD 15 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 1 (chunk 2 (twoSlices (chunk 6 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n16done : below 11 ((nextStates 11 state21).getD 16 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n25done : below 11 ((nextStates 11 state21).getD 25 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 4 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n26done : below 11 ((nextStates 11 state21).getD 26 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21n32done : below 11 ((nextStates 11 state21).getD 32 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r21done : below 12 state21 = true :=
  closeChunks 9 (childChunk r21n0done (chunk 1 (childChunk r21n2done (childChunk r21n3done (childChunk r21n4done (childChunk r21n5done (chunk 1 (childChunk r21n7done (childChunk r21n8done (childChunk r21n9done (childChunk r21n10done (chunk 1 (chunk 2 (chunk 1 (childChunk r21n15done (childChunk r21n16done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r21n25done (childChunk r21n26done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r21n32done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n0done : below 11 ((nextStates 11 state22).getD 0 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (fourSlices (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n1done : below 11 ((nextStates 11 state22).getD 1 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n2done : below 11 ((nextStates 11 state22).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (fourSlices (chunk 1 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n3done : below 11 ((nextStates 11 state22).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (chunk 3 (eightSlices (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n7done : below 11 ((nextStates 11 state22).getD 7 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (chunk 6 (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n8done : below 11 ((nextStates 11 state22).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n9done : below 11 ((nextStates 11 state22).getD 9 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n11done : below 11 ((nextStates 11 state22).getD 11 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n13done : below 11 ((nextStates 11 state22).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n15done : below 11 ((nextStates 11 state22).getD 15 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n17done : below 11 ((nextStates 11 state22).getD 17 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 4 (by decide +kernel))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n18done : below 11 ((nextStates 11 state22).getD 18 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n19done : below 11 ((nextStates 11 state22).getD 19 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n24done : below 11 ((nextStates 11 state22).getD 24 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 2 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n25done : below 11 ((nextStates 11 state22).getD 25 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (twoSlices (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n26done : below 11 ((nextStates 11 state22).getD 26 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n28done : below 11 ((nextStates 11 state22).getD 28 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (sixteenSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n35done : below 11 ((nextStates 11 state22).getD 35 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n36done : below 11 ((nextStates 11 state22).getD 36 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n37done : below 11 ((nextStates 11 state22).getD 37 state0) = true :=
  closeChunks 8 (fourSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n38done : below 11 ((nextStates 11 state22).getD 38 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n39done : below 11 ((nextStates 11 state22).getD 39 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n44done : below 11 ((nextStates 11 state22).getD 44 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n45done : below 11 ((nextStates 11 state22).getD 45 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22n49done : below 11 ((nextStates 11 state22).getD 49 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r22done : below 12 state22 = true :=
  closeChunks 9 (childChunk r22n0done (childChunk r22n1done (childChunk r22n2done (childChunk r22n3done (chunk 2 (chunk 1 (childChunk r22n7done (childChunk r22n8done (childChunk r22n9done (chunk 1 (childChunk r22n11done (chunk 1 (childChunk r22n13done (chunk 1 (childChunk r22n15done (chunk 1 (childChunk r22n17done (childChunk r22n18done (childChunk r22n19done (chunk 1 (chunk 1 (chunk 2 (childChunk r22n24done (childChunk r22n25done (childChunk r22n26done (chunk 1 (childChunk r22n28done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (childChunk r22n35done (childChunk r22n36done (childChunk r22n37done (childChunk r22n38done (childChunk r22n39done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r22n44done (childChunk r22n45done (chunk 2 (chunk 1 (childChunk r22n49done (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n0done : below 11 ((nextStates 11 state23).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n1done : below 11 ((nextStates 11 state23).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n3done : below 11 ((nextStates 11 state23).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (fourSlices (chunk 6 (chunk 4 (by decide +kernel)))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n4done : below 11 ((nextStates 11 state23).getD 4 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n5done : below 11 ((nextStates 11 state23).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n8done : below 11 ((nextStates 11 state23).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n9done : below 11 ((nextStates 11 state23).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n10done : below 11 ((nextStates 11 state23).getD 10 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n15done : below 11 ((nextStates 11 state23).getD 15 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 1 (chunk 2 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n16done : below 11 ((nextStates 11 state23).getD 16 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n17done : below 11 ((nextStates 11 state23).getD 17 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n21done : below 11 ((nextStates 11 state23).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n25done : below 11 ((nextStates 11 state23).getD 25 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n27done : below 11 ((nextStates 11 state23).getD 27 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n28done : below 11 ((nextStates 11 state23).getD 28 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n29done : below 11 ((nextStates 11 state23).getD 29 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n30done : below 11 ((nextStates 11 state23).getD 30 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n36done : below 11 ((nextStates 11 state23).getD 36 state0) = true :=
  closeChunks 8 (eightSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n37done : below 11 ((nextStates 11 state23).getD 37 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n42done : below 11 ((nextStates 11 state23).getD 42 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n48done : below 11 ((nextStates 11 state23).getD 48 state0) = true :=
  closeChunks 8 (twoSlices (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n54done : below 11 ((nextStates 11 state23).getD 54 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23n68done : below 11 ((nextStates 11 state23).getD 68 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r23done : below 12 state23 = true :=
  closeChunks 9 (childChunk r23n0done (childChunk r23n1done (chunk 1 (childChunk r23n3done (childChunk r23n4done (childChunk r23n5done (chunk 2 (childChunk r23n8done (childChunk r23n9done (childChunk r23n10done (chunk 1 (chunk 2 (chunk 1 (childChunk r23n15done (childChunk r23n16done (childChunk r23n17done (chunk 1 (chunk 1 (chunk 1 (childChunk r23n21done (chunk 2 (chunk 1 (childChunk r23n25done (chunk 1 (childChunk r23n27done (childChunk r23n28done (childChunk r23n29done (childChunk r23n30done (chunk 1 (chunk 2 (chunk 2 (childChunk r23n36done (childChunk r23n37done (chunk 1 (chunk 1 (chunk 2 (childChunk r23n42done (chunk 1 (chunk 2 (chunk 2 (childChunk r23n48done (chunk 1 (chunk 2 (chunk 2 (childChunk r23n54done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r23n68done (chunk 1 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n0done : below 11 ((nextStates 11 state24).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (fourSlices (chunk 1 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n1done : below 11 ((nextStates 11 state24).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (fourSlices (chunk 4 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n2done : below 11 ((nextStates 11 state24).getD 2 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n4done : below 11 ((nextStates 11 state24).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n5done : below 11 ((nextStates 11 state24).getD 5 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n6done : below 11 ((nextStates 11 state24).getD 6 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n7done : below 11 ((nextStates 11 state24).getD 7 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n8done : below 11 ((nextStates 11 state24).getD 8 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n13done : below 11 ((nextStates 11 state24).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n14done : below 11 ((nextStates 11 state24).getD 14 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 2 (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n15done : below 11 ((nextStates 11 state24).getD 15 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n16done : below 11 ((nextStates 11 state24).getD 16 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24n24done : below 11 ((nextStates 11 state24).getD 24 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r24done : below 12 state24 = true :=
  closeChunks 9 (childChunk r24n0done (childChunk r24n1done (childChunk r24n2done (chunk 1 (childChunk r24n4done (childChunk r24n5done (childChunk r24n6done (childChunk r24n7done (childChunk r24n8done (chunk 1 (chunk 2 (chunk 1 (childChunk r24n13done (childChunk r24n14done (childChunk r24n15done (childChunk r24n16done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (childChunk r24n24done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n0n17done : below 10 ((nextStates 10 ((nextStates 11 state25).getD 0 state0)).getD 17 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n0done : below 11 ((nextStates 11 state25).getD 0 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 6 (chunk 3 (chunk 1 (chunk 1 (childChunk r25n0n17done (fourSlices (chunk 2 (by decide +kernel))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n2n2done : below 10 ((nextStates 10 ((nextStates 11 state25).getD 2 state0)).getD 2 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n2done : below 11 ((nextStates 11 state25).getD 2 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (childChunk r25n2n2done (chunk 3 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n3done : below 11 ((nextStates 11 state25).getD 3 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n4done : below 11 ((nextStates 11 state25).getD 4 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n8done : below 11 ((nextStates 11 state25).getD 8 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (fourSlices (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n14done : below 11 ((nextStates 11 state25).getD 14 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 3 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n23done : below 11 ((nextStates 11 state25).getD 23 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25n24done : below 11 ((nextStates 11 state25).getD 24 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r25done : below 12 state25 = true :=
  closeChunks 9 (childChunk r25n0done (chunk 1 (childChunk r25n2done (childChunk r25n3done (childChunk r25n4done (chunk 1 (chunk 2 (childChunk r25n8done (chunk 1 (chunk 2 (chunk 2 (childChunk r25n14done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r25n23done (childChunk r25n24done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n0n6done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 0 state0)).getD 6 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n0n23done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 0 state0)).getD 23 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n0done : below 11 ((nextStates 11 state26).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (childChunk r26n0n6done (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (childChunk r26n0n23done (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 1 (by decide +kernel))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n1n6done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 1 state0)).getD 6 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n1n17done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 1 state0)).getD 17 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n1done : below 11 ((nextStates 11 state26).getD 1 state0) = true :=
  closeChunks 8 (chunk 6 (childChunk r26n1n6done (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r26n1n17done (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 3 (by decide +kernel))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n0done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n3done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 3 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n8done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 8 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n15done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 15 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n17done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 17 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n19done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 19 state0) = true :=
  closeChunks 7 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n21done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 21 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3n30done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 3 state0)).getD 30 state0) = true :=
  closeChunks 7 (chunk 3 (chunk 3 (chunk 2 (chunk 3 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n3done : below 11 ((nextStates 11 state26).getD 3 state0) = true :=
  closeChunks 8 (childChunk r26n3n0done (chunk 1 (chunk 1 (childChunk r26n3n3done (chunk 2 (chunk 1 (chunk 1 (childChunk r26n3n8done (chunk 3 (chunk 3 (childChunk r26n3n15done (chunk 1 (childChunk r26n3n17done (chunk 1 (childChunk r26n3n19done (chunk 1 (childChunk r26n3n21done (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (childChunk r26n3n30done (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 4 (by decide +kernel)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n4n4done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 4 state0)).getD 4 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n4done : below 11 ((nextStates 11 state26).getD 4 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 1 (childChunk r26n4n4done (chunk 1 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 4 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n5n3done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 5 state0)).getD 3 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n5n9done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 5 state0)).getD 9 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n5done : below 11 ((nextStates 11 state26).getD 5 state0) = true :=
  closeChunks 8 (chunk 3 (childChunk r26n5n3done (chunk 2 (chunk 3 (childChunk r26n5n9done (chunk 2 (fourSlices (chunk 2 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n6done : below 11 ((nextStates 11 state26).getD 6 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 4 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n7done : below 11 ((nextStates 11 state26).getD 7 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 6 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (fourSlices (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n8n16done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 8 state0)).getD 16 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n8done : below 11 ((nextStates 11 state26).getD 8 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 1 (childChunk r26n8n16done (chunk 1 (fourSlices (chunk 3 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n9done : below 11 ((nextStates 11 state26).getD 9 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (chunk 1 (chunk 2 (sixteenSlices (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n11done : below 11 ((nextStates 11 state26).getD 11 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n13n0done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 13 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n13done : below 11 ((nextStates 11 state26).getD 13 state0) = true :=
  closeChunks 8 (childChunk r26n13n0done (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 1 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n14done : below 11 ((nextStates 11 state26).getD 14 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n15done : below 11 ((nextStates 11 state26).getD 15 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n16done : below 11 ((nextStates 11 state26).getD 16 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n18done : below 11 ((nextStates 11 state26).getD 18 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n20done : below 11 ((nextStates 11 state26).getD 20 state0) = true :=
  closeChunks 8 (twoSlices (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n25n0done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 25 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n25done : below 11 ((nextStates 11 state26).getD 25 state0) = true :=
  closeChunks 8 (childChunk r26n25n0done (chunk 2 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (by decide +kernel))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n26n0done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 26 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n26done : below 11 ((nextStates 11 state26).getD 26 state0) = true :=
  closeChunks 8 (childChunk r26n26n0done (chunk 2 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n27done : below 11 ((nextStates 11 state26).getD 27 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n28done : below 11 ((nextStates 11 state26).getD 28 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n29done : below 11 ((nextStates 11 state26).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n31n6done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 31 state0)).getD 6 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n31n7done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 31 state0)).getD 7 state0) = true :=
  closeChunks 7 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n31done : below 11 ((nextStates 11 state26).getD 31 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (childChunk r26n31n6done (childChunk r26n31n7done (chunk 1 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n32done : below 11 ((nextStates 11 state26).getD 32 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n36done : below 11 ((nextStates 11 state26).getD 36 state0) = true :=
  closeChunks 8 (twoSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n38done : below 11 ((nextStates 11 state26).getD 38 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (fourSlices (chunk 4 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n39n0done : below 10 ((nextStates 10 ((nextStates 11 state26).getD 39 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n39done : below 11 ((nextStates 11 state26).getD 39 state0) = true :=
  closeChunks 8 (childChunk r26n39n0done (chunk 2 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n40done : below 11 ((nextStates 11 state26).getD 40 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n41done : below 11 ((nextStates 11 state26).getD 41 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n42done : below 11 ((nextStates 11 state26).getD 42 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n44done : below 11 ((nextStates 11 state26).getD 44 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n45done : below 11 ((nextStates 11 state26).getD 45 state0) = true :=
  closeChunks 8 (fourSlices (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n47done : below 11 ((nextStates 11 state26).getD 47 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n48done : below 11 ((nextStates 11 state26).getD 48 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26n52done : below 11 ((nextStates 11 state26).getD 52 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (chunk 6 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r26done : below 12 state26 = true :=
  closeChunks 9 (childChunk r26n0done (childChunk r26n1done (chunk 1 (childChunk r26n3done (childChunk r26n4done (childChunk r26n5done (childChunk r26n6done (childChunk r26n7done (childChunk r26n8done (childChunk r26n9done (chunk 1 (childChunk r26n11done (chunk 1 (childChunk r26n13done (childChunk r26n14done (childChunk r26n15done (childChunk r26n16done (chunk 1 (childChunk r26n18done (chunk 1 (childChunk r26n20done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r26n25done (childChunk r26n26done (childChunk r26n27done (childChunk r26n28done (childChunk r26n29done (chunk 1 (childChunk r26n31done (childChunk r26n32done (chunk 1 (chunk 2 (childChunk r26n36done (chunk 1 (childChunk r26n38done (childChunk r26n39done (childChunk r26n40done (childChunk r26n41done (childChunk r26n42done (chunk 1 (childChunk r26n44done (childChunk r26n45done (chunk 1 (childChunk r26n47done (childChunk r26n48done (chunk 1 (chunk 2 (childChunk r26n52done (chunk 1 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n0done : below 11 ((nextStates 11 state27).getD 0 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 4 (by decide +kernel)))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n2n0done : below 10 ((nextStates 10 ((nextStates 11 state27).getD 2 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n2done : below 11 ((nextStates 11 state27).getD 2 state0) = true :=
  closeChunks 8 (childChunk r27n2n0done (chunk 2 (chunk 1 (chunk 2 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 4 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n3done : below 11 ((nextStates 11 state27).getD 3 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 5 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n4done : below 11 ((nextStates 11 state27).getD 4 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n5done : below 11 ((nextStates 11 state27).getD 5 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (fourSlices (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n7done : below 11 ((nextStates 11 state27).getD 7 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n8done : below 11 ((nextStates 11 state27).getD 8 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n9done : below 11 ((nextStates 11 state27).getD 9 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n10done : below 11 ((nextStates 11 state27).getD 10 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n15done : below 11 ((nextStates 11 state27).getD 15 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n16done : below 11 ((nextStates 11 state27).getD 16 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n20done : below 11 ((nextStates 11 state27).getD 20 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 1 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n27done : below 11 ((nextStates 11 state27).getD 27 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n28done : below 11 ((nextStates 11 state27).getD 28 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n29done : below 11 ((nextStates 11 state27).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27n40done : below 11 ((nextStates 11 state27).getD 40 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r27done : below 12 state27 = true :=
  closeChunks 9 (childChunk r27n0done (chunk 1 (childChunk r27n2done (childChunk r27n3done (childChunk r27n4done (childChunk r27n5done (chunk 1 (childChunk r27n7done (childChunk r27n8done (childChunk r27n9done (childChunk r27n10done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r27n15done (childChunk r27n16done (chunk 1 (chunk 1 (chunk 1 (childChunk r27n20done (chunk 1 (chunk 2 (chunk 2 (chunk 1 (childChunk r27n27done (childChunk r27n28done (childChunk r27n29done (chunk 1 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (childChunk r27n40done (chunk 1 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n0n2done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 0 state0)).getD 2 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n0n5done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 0 state0)).getD 5 state0) = true :=
  closeChunks 7 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n0done : below 11 ((nextStates 11 state28).getD 0 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (childChunk r28n0n2done (chunk 1 (chunk 1 (childChunk r28n0n5done (chunk 3 (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 3 (by decide +kernel)))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n1done : below 11 ((nextStates 11 state28).getD 1 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n2done : below 11 ((nextStates 11 state28).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 1 (chunk 1 (chunk 1 (fourSlices (chunk 1 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n3done : below 11 ((nextStates 11 state28).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n5done : below 11 ((nextStates 11 state28).getD 5 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n7done : below 11 ((nextStates 11 state28).getD 7 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (twoSlices (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n8done : below 11 ((nextStates 11 state28).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n9done : below 11 ((nextStates 11 state28).getD 9 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n11done : below 11 ((nextStates 11 state28).getD 11 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n13done : below 11 ((nextStates 11 state28).getD 13 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n15done : below 11 ((nextStates 11 state28).getD 15 state0) = true :=
  closeChunks 8 (eightSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n17n0done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 17 state0)).getD 0 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n17n8done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 17 state0)).getD 8 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n17done : below 11 ((nextStates 11 state28).getD 17 state0) = true :=
  closeChunks 8 (childChunk r28n17n0done (chunk 2 (chunk 1 (chunk 2 (chunk 1 (chunk 1 (childChunk r28n17n8done (chunk 3 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n18done : below 11 ((nextStates 11 state28).getD 18 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (twoSlices (chunk 3 (chunk 3 (chunk 6 (chunk 3 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n19n3done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 19 state0)).getD 3 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n19done : below 11 ((nextStates 11 state28).getD 19 state0) = true :=
  closeChunks 8 (chunk 3 (childChunk r28n19n3done (chunk 2 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n20done : below 11 ((nextStates 11 state28).getD 20 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n24done : below 11 ((nextStates 11 state28).getD 24 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 4 (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n25done : below 11 ((nextStates 11 state28).getD 25 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n26done : below 11 ((nextStates 11 state28).getD 26 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n28done : below 11 ((nextStates 11 state28).getD 28 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n29done : below 11 ((nextStates 11 state28).getD 29 state0) = true :=
  closeChunks 8 (fourSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n31done : below 11 ((nextStates 11 state28).getD 31 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n34done : below 11 ((nextStates 11 state28).getD 34 state0) = true :=
  closeChunks 8 (twoSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n36done : below 11 ((nextStates 11 state28).getD 36 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (twoSlices (chunk 6 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n37n2done : below 10 ((nextStates 10 ((nextStates 11 state28).getD 37 state0)).getD 2 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n37done : below 11 ((nextStates 11 state28).getD 37 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (childChunk r28n37n2done (chunk 3 (chunk 6 (chunk 3 (chunk 3 (fourSlices (chunk 3 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n38done : below 11 ((nextStates 11 state28).getD 38 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n39done : below 11 ((nextStates 11 state28).getD 39 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n40done : below 11 ((nextStates 11 state28).getD 40 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n45done : below 11 ((nextStates 11 state28).getD 45 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28n50done : below 11 ((nextStates 11 state28).getD 50 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r28done : below 12 state28 = true :=
  closeChunks 9 (childChunk r28n0done (childChunk r28n1done (childChunk r28n2done (childChunk r28n3done (chunk 1 (childChunk r28n5done (chunk 1 (childChunk r28n7done (childChunk r28n8done (childChunk r28n9done (chunk 1 (childChunk r28n11done (chunk 1 (childChunk r28n13done (chunk 1 (childChunk r28n15done (chunk 1 (childChunk r28n17done (childChunk r28n18done (childChunk r28n19done (childChunk r28n20done (chunk 1 (chunk 2 (childChunk r28n24done (childChunk r28n25done (childChunk r28n26done (chunk 1 (childChunk r28n28done (childChunk r28n29done (chunk 1 (childChunk r28n31done (chunk 2 (childChunk r28n34done (chunk 1 (childChunk r28n36done (childChunk r28n37done (childChunk r28n38done (childChunk r28n39done (childChunk r28n40done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r28n45done (chunk 1 (chunk 1 (chunk 2 (childChunk r28n50done (chunk 1 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n0done : below 11 ((nextStates 11 state29).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n1done : below 11 ((nextStates 11 state29).getD 1 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n3n27done : below 10 ((nextStates 10 ((nextStates 11 state29).getD 3 state0)).getD 27 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n3done : below 11 ((nextStates 11 state29).getD 3 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (twoSlices (chunk 3 (chunk 1 (chunk 2 (chunk 3 (childChunk r29n3n27done (chunk 2 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n4done : below 11 ((nextStates 11 state29).getD 4 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n5n2done : below 10 ((nextStates 10 ((nextStates 11 state29).getD 5 state0)).getD 2 state0) = true :=
  closeChunks 7 (twoSlices (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n5done : below 11 ((nextStates 11 state29).getD 5 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 1 (childChunk r29n5n2done (chunk 3 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n6done : below 11 ((nextStates 11 state29).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n8done : below 11 ((nextStates 11 state29).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n9done : below 11 ((nextStates 11 state29).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n10done : below 11 ((nextStates 11 state29).getD 10 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n15done : below 11 ((nextStates 11 state29).getD 15 state0) = true :=
  closeChunks 8 (twoSlices (chunk 1 (chunk 2 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (fourSlices (chunk 6 (chunk 1 (by decide +kernel))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n16done : below 11 ((nextStates 11 state29).getD 16 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (sixteenSlices (fourSlices (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n17done : below 11 ((nextStates 11 state29).getD 17 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n19done : below 11 ((nextStates 11 state29).getD 19 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n21done : below 11 ((nextStates 11 state29).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n25done : below 11 ((nextStates 11 state29).getD 25 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n27n16done : below 10 ((nextStates 10 ((nextStates 11 state29).getD 27 state0)).getD 16 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n27done : below 11 ((nextStates 11 state29).getD 27 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (childChunk r29n27n16done (chunk 1 (chunk 6 (chunk 3 (chunk 3 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n28done : below 11 ((nextStates 11 state29).getD 28 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n29done : below 11 ((nextStates 11 state29).getD 29 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n30done : below 11 ((nextStates 11 state29).getD 30 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (fourSlices (twoSlices (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n31done : below 11 ((nextStates 11 state29).getD 31 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n36done : below 11 ((nextStates 11 state29).getD 36 state0) = true :=
  closeChunks 8 (eightSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n37done : below 11 ((nextStates 11 state29).getD 37 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n38done : below 11 ((nextStates 11 state29).getD 38 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n42done : below 11 ((nextStates 11 state29).getD 42 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n46done : below 11 ((nextStates 11 state29).getD 46 state0) = true :=
  closeChunks 8 (twoSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n52done : below 11 ((nextStates 11 state29).getD 52 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n56done : below 11 ((nextStates 11 state29).getD 56 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n57done : below 11 ((nextStates 11 state29).getD 57 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29n70done : below 11 ((nextStates 11 state29).getD 70 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r29done : below 12 state29 = true :=
  closeChunks 9 (childChunk r29n0done (childChunk r29n1done (chunk 1 (childChunk r29n3done (childChunk r29n4done (childChunk r29n5done (childChunk r29n6done (chunk 1 (childChunk r29n8done (childChunk r29n9done (childChunk r29n10done (chunk 1 (chunk 2 (chunk 1 (childChunk r29n15done (childChunk r29n16done (childChunk r29n17done (chunk 1 (childChunk r29n19done (chunk 1 (childChunk r29n21done (chunk 2 (chunk 1 (childChunk r29n25done (chunk 1 (childChunk r29n27done (childChunk r29n28done (childChunk r29n29done (childChunk r29n30done (childChunk r29n31done (chunk 2 (chunk 2 (childChunk r29n36done (childChunk r29n37done (childChunk r29n38done (chunk 1 (chunk 1 (chunk 1 (childChunk r29n42done (chunk 1 (chunk 2 (childChunk r29n46done (chunk 1 (chunk 2 (chunk 2 (childChunk r29n52done (chunk 1 (chunk 2 (childChunk r29n56done (childChunk r29n57done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r29n70done (chunk 1 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n0done : below 11 ((nextStates 11 state30).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n1done : below 11 ((nextStates 11 state30).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n2done : below 11 ((nextStates 11 state30).getD 2 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n3done : below 11 ((nextStates 11 state30).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n8done : below 11 ((nextStates 11 state30).getD 8 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n10done : below 11 ((nextStates 11 state30).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n19done : below 11 ((nextStates 11 state30).getD 19 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n20done : below 11 ((nextStates 11 state30).getD 20 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 3 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30n22done : below 11 ((nextStates 11 state30).getD 22 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 2 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r30done : below 12 state30 = true :=
  closeChunks 9 (childChunk r30n0done (childChunk r30n1done (childChunk r30n2done (childChunk r30n3done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r30n8done (chunk 1 (childChunk r30n10done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r30n19done (childChunk r30n20done (chunk 1 (childChunk r30n22done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (by decide +kernel)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n0done : below 11 ((nextStates 11 state31).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n2n23done : below 10 ((nextStates 10 ((nextStates 11 state31).getD 2 state0)).getD 23 state0) = true :=
  closeChunks 7 (eightSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n2done : below 11 ((nextStates 11 state31).getD 2 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (chunk 1 (chunk 1 (childChunk r31n2n23done (fourSlices (chunk 3 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n3done : below 11 ((nextStates 11 state31).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (twoSlices (chunk 6 (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n4done : below 11 ((nextStates 11 state31).getD 4 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n6done : below 11 ((nextStates 11 state31).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n10done : below 11 ((nextStates 11 state31).getD 10 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n11done : below 11 ((nextStates 11 state31).getD 11 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n19done : below 11 ((nextStates 11 state31).getD 19 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (chunk 2 (fourSlices (twoSlices (by decide +kernel))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31n20done : below 11 ((nextStates 11 state31).getD 20 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r31done : below 12 state31 = true :=
  closeChunks 9 (childChunk r31n0done (chunk 1 (childChunk r31n2done (childChunk r31n3done (childChunk r31n4done (chunk 1 (childChunk r31n6done (chunk 1 (chunk 2 (childChunk r31n10done (childChunk r31n11done (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r31n19done (childChunk r31n20done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n0done : below 11 ((nextStates 11 state32).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n1done : below 11 ((nextStates 11 state32).getD 1 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (sixteenSlices (chunk 2 (by decide +kernel)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n3n33done : below 10 ((nextStates 10 ((nextStates 11 state32).getD 3 state0)).getD 33 state0) = true :=
  closeChunks 7 (eightSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n3done : below 11 ((nextStates 11 state32).getD 3 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (twoSlices (chunk 1 (chunk 1 (chunk 1 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (childChunk r32n3n33done (chunk 2 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 1 (by decide +kernel))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n4done : below 11 ((nextStates 11 state32).getD 4 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 2 (chunk 6 (chunk 1 (chunk 2 (chunk 3 (fourSlices (chunk 6 (chunk 4 (by decide +kernel)))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n5done : below 11 ((nextStates 11 state32).getD 5 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n6done : below 11 ((nextStates 11 state32).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n7done : below 11 ((nextStates 11 state32).getD 7 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n8done : below 11 ((nextStates 11 state32).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n9done : below 11 ((nextStates 11 state32).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n10done : below 11 ((nextStates 11 state32).getD 10 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n11done : below 11 ((nextStates 11 state32).getD 11 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n15done : below 11 ((nextStates 11 state32).getD 15 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n17done : below 11 ((nextStates 11 state32).getD 17 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 6 (chunk 5 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n19done : below 11 ((nextStates 11 state32).getD 19 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n21done : below 11 ((nextStates 11 state32).getD 21 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n25done : below 11 ((nextStates 11 state32).getD 25 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n26done : below 11 ((nextStates 11 state32).getD 26 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n27done : below 11 ((nextStates 11 state32).getD 27 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n32n12done : below 10 ((nextStates 10 ((nextStates 11 state32).getD 32 state0)).getD 12 state0) = true :=
  closeChunks 7 (eightSlices (chunk 6 (chunk 1 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n32n20done : below 10 ((nextStates 10 ((nextStates 11 state32).getD 32 state0)).getD 20 state0) = true :=
  closeChunks 7 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n32done : below 11 ((nextStates 11 state32).getD 32 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (chunk 3 (chunk 3 (childChunk r32n32n12done (chunk 2 (chunk 3 (chunk 1 (chunk 1 (childChunk r32n32n20done (chunk 3 (chunk 3 (chunk 3 (fourSlices (chunk 2 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n33done : below 11 ((nextStates 11 state32).getD 33 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 2 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n34done : below 11 ((nextStates 11 state32).getD 34 state0) = true :=
  closeChunks 8 (chunk 1 (chunk 2 (chunk 3 (chunk 6 (chunk 3 (chunk 1 (chunk 2 (chunk 3 (chunk 3 (twoSlices (chunk 3 (chunk 3 (twoSlices (by decide +kernel))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n35done : below 11 ((nextStates 11 state32).getD 35 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n36done : below 11 ((nextStates 11 state32).getD 36 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n45done : below 11 ((nextStates 11 state32).getD 45 state0) = true :=
  closeChunks 8 (twoSlices (chunk 2 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n53done : below 11 ((nextStates 11 state32).getD 53 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n54done : below 11 ((nextStates 11 state32).getD 54 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n57done : below 11 ((nextStates 11 state32).getD 57 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32n70done : below 11 ((nextStates 11 state32).getD 70 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r32done : below 12 state32 = true :=
  closeChunks 9 (childChunk r32n0done (childChunk r32n1done (chunk 1 (childChunk r32n3done (childChunk r32n4done (childChunk r32n5done (childChunk r32n6done (childChunk r32n7done (childChunk r32n8done (childChunk r32n9done (childChunk r32n10done (childChunk r32n11done (chunk 2 (chunk 1 (childChunk r32n15done (chunk 1 (childChunk r32n17done (chunk 1 (childChunk r32n19done (chunk 1 (childChunk r32n21done (chunk 1 (chunk 1 (chunk 1 (childChunk r32n25done (childChunk r32n26done (childChunk r32n27done (chunk 2 (chunk 2 (childChunk r32n32done (childChunk r32n33done (childChunk r32n34done (childChunk r32n35done (childChunk r32n36done (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (chunk 1 (childChunk r32n45done (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r32n53done (childChunk r32n54done (chunk 1 (chunk 1 (childChunk r32n57done (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r32n70done (chunk 1 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n0done : below 11 ((nextStates 11 state33).getD 0 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (chunk 3 (sixteenSlices (chunk 6 (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n2done : below 11 ((nextStates 11 state33).getD 2 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n6done : below 11 ((nextStates 11 state33).getD 6 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n8done : below 11 ((nextStates 11 state33).getD 8 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n9done : below 11 ((nextStates 11 state33).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n10done : below 11 ((nextStates 11 state33).getD 10 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n17done : below 11 ((nextStates 11 state33).getD 17 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n18done : below 11 ((nextStates 11 state33).getD 18 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33n36done : below 11 ((nextStates 11 state33).getD 36 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r33done : below 12 state33 = true :=
  closeChunks 9 (childChunk r33n0done (chunk 1 (childChunk r33n2done (chunk 1 (chunk 1 (chunk 1 (childChunk r33n6done (chunk 1 (childChunk r33n8done (childChunk r33n9done (childChunk r33n10done (chunk 1 (chunk 1 (chunk 1 (chunk 2 (chunk 1 (childChunk r33n17done (childChunk r33n18done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r33n36done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n0done : below 11 ((nextStates 11 state34).getD 0 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n1done : below 11 ((nextStates 11 state34).getD 1 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n2done : below 11 ((nextStates 11 state34).getD 2 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n3done : below 11 ((nextStates 11 state34).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n7done : below 11 ((nextStates 11 state34).getD 7 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n8done : below 11 ((nextStates 11 state34).getD 8 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n11done : below 11 ((nextStates 11 state34).getD 11 state0) = true :=
  closeChunks 8 (fourSlices (chunk 6 (chunk 5 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n15done : below 11 ((nextStates 11 state34).getD 15 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n19done : below 11 ((nextStates 11 state34).getD 19 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n21done : below 11 ((nextStates 11 state34).getD 21 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (chunk 1 (fourSlices (chunk 6 (chunk 1 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n22n29done : below 10 ((nextStates 10 ((nextStates 11 state34).getD 22 state0)).getD 29 state0) = true :=
  closeChunks 7 (fourSlices (twoSlices (chunk 6 (chunk 1 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n22done : below 11 ((nextStates 11 state34).getD 22 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (childChunk r34n22n29done (twoSlices (chunk 3 (chunk 3 (twoSlices (chunk 2 (by decide +kernel))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n23done : below 11 ((nextStates 11 state34).getD 23 state0) = true :=
  closeChunks 8 (fourSlices (twoSlices (chunk 4 (by decide +kernel))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n24done : below 11 ((nextStates 11 state34).getD 24 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n25done : below 11 ((nextStates 11 state34).getD 25 state0) = true :=
  closeChunks 8 (fourSlices (chunk 4 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n30n26done : below 10 ((nextStates 10 ((nextStates 11 state34).getD 30 state0)).getD 26 state0) = true :=
  closeChunks 7 (eightSlices (chunk 5 (by decide +kernel)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n30done : below 11 ((nextStates 11 state34).getD 30 state0) = true :=
  closeChunks 8 (twoSlices (chunk 6 (chunk 3 (chunk 3 (chunk 1 (chunk 1 (childChunk r34n30n26done (chunk 3 (fourSlices (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n31done : below 11 ((nextStates 11 state34).getD 31 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n32done : below 11 ((nextStates 11 state34).getD 32 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 3 (fourSlices (twoSlices (chunk 6 (chunk 3 (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n33done : below 11 ((nextStates 11 state34).getD 33 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n34done : below 11 ((nextStates 11 state34).getD 34 state0) = true :=
  closeChunks 8 (twoSlices (chunk 3 (chunk 3 (chunk 3 (chunk 3 (chunk 6 (chunk 3 (chunk 3 (chunk 6 (by decide +kernel))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n36done : below 11 ((nextStates 11 state34).getD 36 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n51done : below 11 ((nextStates 11 state34).getD 51 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n54done : below 11 ((nextStates 11 state34).getD 54 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34n55done : below 11 ((nextStates 11 state34).getD 55 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r34done : below 12 state34 = true :=
  closeChunks 9 (childChunk r34n0done (childChunk r34n1done (childChunk r34n2done (childChunk r34n3done (chunk 2 (chunk 1 (childChunk r34n7done (childChunk r34n8done (chunk 1 (chunk 1 (childChunk r34n11done (chunk 1 (chunk 1 (chunk 1 (childChunk r34n15done (chunk 1 (chunk 1 (chunk 1 (childChunk r34n19done (chunk 1 (childChunk r34n21done (childChunk r34n22done (childChunk r34n23done (childChunk r34n24done (childChunk r34n25done (chunk 2 (chunk 2 (childChunk r34n30done (childChunk r34n31done (childChunk r34n32done (childChunk r34n33done (childChunk r34n34done (chunk 1 (childChunk r34n36done (chunk 1 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r34n51done (chunk 1 (chunk 1 (childChunk r34n54done (childChunk r34n55done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (chunk 1 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n3done : below 11 ((nextStates 11 state35).getD 3 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n4done : below 11 ((nextStates 11 state35).getD 4 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n5done : below 11 ((nextStates 11 state35).getD 5 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n6done : below 11 ((nextStates 11 state35).getD 6 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n7done : below 11 ((nextStates 11 state35).getD 7 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n9done : below 11 ((nextStates 11 state35).getD 9 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n11done : below 11 ((nextStates 11 state35).getD 11 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n14done : below 11 ((nextStates 11 state35).getD 14 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n18n4done : below 10 ((nextStates 10 ((nextStates 11 state35).getD 18 state0)).getD 4 state0) = true :=
  closeChunks 7 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n18done : below 11 ((nextStates 11 state35).getD 18 state0) = true :=
  closeChunks 8 (chunk 3 (chunk 1 (childChunk r35n18n4done (chunk 1 (chunk 6 (chunk 1 (chunk 1 (chunk 1 (chunk 3 (twoSlices (chunk 3 (chunk 3 (eightSlices (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n19done : below 11 ((nextStates 11 state35).getD 19 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n20done : below 11 ((nextStates 11 state35).getD 20 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n21done : below 11 ((nextStates 11 state35).getD 21 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n23done : below 11 ((nextStates 11 state35).getD 23 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n26done : below 11 ((nextStates 11 state35).getD 26 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n28done : below 11 ((nextStates 11 state35).getD 28 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n33done : below 11 ((nextStates 11 state35).getD 33 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n39done : below 11 ((nextStates 11 state35).getD 39 state0) = true :=
  closeChunks 8 (chunk 6 (chunk 3 (chunk 3 (sixteenSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n40done : below 11 ((nextStates 11 state35).getD 40 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n41done : below 11 ((nextStates 11 state35).getD 41 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n45done : below 11 ((nextStates 11 state35).getD 45 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n50done : below 11 ((nextStates 11 state35).getD 50 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n51done : below 11 ((nextStates 11 state35).getD 51 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n52done : below 11 ((nextStates 11 state35).getD 52 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n55done : below 11 ((nextStates 11 state35).getD 55 state0) = true :=
  closeChunks 8 (fourSlices (chunk 3 (chunk 3 (chunk 3 (chunk 3 (eightSlices (fourSlices (twoSlices (chunk 6 (chunk 2 (by decide +kernel)))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n56done : below 11 ((nextStates 11 state35).getD 56 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n57done : below 11 ((nextStates 11 state35).getD 57 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n58done : below 11 ((nextStates 11 state35).getD 58 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n60done : below 11 ((nextStates 11 state35).getD 60 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n62done : below 11 ((nextStates 11 state35).getD 62 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n96done : below 11 ((nextStates 11 state35).getD 96 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35n105done : below 11 ((nextStates 11 state35).getD 105 state0) = true :=
  closeChunks 8 (sixteenSlices (fourSlices (chunk 6 (chunk 2 (by decide +kernel)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r35done : below 12 state35 = true :=
  closeChunks 9 (chunk 1 (chunk 1 (chunk 1 (childChunk r35n3done (childChunk r35n4done (childChunk r35n5done (childChunk r35n6done (childChunk r35n7done (chunk 1 (childChunk r35n9done (chunk 1 (childChunk r35n11done (chunk 2 (childChunk r35n14done (chunk 1 (chunk 2 (childChunk r35n18done (childChunk r35n19done (childChunk r35n20done (childChunk r35n21done (chunk 1 (childChunk r35n23done (chunk 1 (chunk 1 (childChunk r35n26done (chunk 1 (childChunk r35n28done (chunk 1 (chunk 2 (chunk 1 (childChunk r35n33done (chunk 2 (chunk 2 (chunk 1 (childChunk r35n39done (childChunk r35n40done (childChunk r35n41done (chunk 1 (chunk 1 (chunk 1 (childChunk r35n45done (chunk 2 (chunk 2 (childChunk r35n50done (childChunk r35n51done (childChunk r35n52done (chunk 1 (chunk 1 (childChunk r35n55done (childChunk r35n56done (childChunk r35n57done (childChunk r35n58done (chunk 1 (childChunk r35n60done (chunk 1 (childChunk r35n62done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (childChunk r35n96done (chunk 1 (chunk 2 (chunk 2 (chunk 2 (chunk 1 (childChunk r35n105done (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (chunk 2 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


theorem allStatesPass : expected.all pass = true := by
  have case0 : pass state0 = true := r0done
  have case1 : pass state1 = true := r1done
  have case2 : pass state2 = true := r2done
  have case3 : pass state3 = true := r3done
  have case4 : pass state4 = true := r4done
  have case5 : pass state5 = true := r5done
  have case6 : pass state6 = true := r6done
  have case7 : pass state7 = true := r7done
  have case8 : pass state8 = true := r8done
  have case9 : pass state9 = true := r9done
  have case10 : pass state10 = true := r10done
  have case11 : pass state11 = true := r11done
  have case12 : pass state12 = true := r12done
  have case13 : pass state13 = true := r13done
  have case14 : pass state14 = true := r14done
  have case15 : pass state15 = true := r15done
  have case16 : pass state16 = true := r16done
  have case17 : pass state17 = true := r17done
  have case18 : pass state18 = true := r18done
  have case19 : pass state19 = true := r19done
  have case20 : pass state20 = true := r20done
  have case21 : pass state21 = true := r21done
  have case22 : pass state22 = true := r22done
  have case23 : pass state23 = true := r23done
  have case24 : pass state24 = true := r24done
  have case25 : pass state25 = true := r25done
  have case26 : pass state26 = true := r26done
  have case27 : pass state27 = true := r27done
  have case28 : pass state28 = true := r28done
  have case29 : pass state29 = true := r29done
  have case30 : pass state30 = true := r30done
  have case31 : pass state31 = true := r31done
  have case32 : pass state32 = true := r32done
  have case33 : pass state33 = true := r33done
  have case34 : pass state34 = true := r34done
  have case35 : pass state35 = true := r35done
  simp only [expected, List.all_cons, List.all_nil, case0, case1, case2, case3, case4, case5, case6, case7, case8, case9, case10, case11, case12, case13, case14, case15, case16, case17, case18, case19, case20, case21, case22, case23, case24, case25, case26, case27, case28, case29, case30, case31, case32, case33, case34, case35, Bool.and_self]
end PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen

theorem PEqualNP.Outside.V_meta_123966__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658443 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen.exactIf PEqualNP.Outside.V_meta_123966__k13.Proof.FromMinors.ExactThirteen.allStatesPass