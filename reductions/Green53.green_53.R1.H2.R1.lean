import OMAReductions.R_Green53_green_53_R1
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The two-colour boundary of Green53, with one parity-check row and shift zero.
The larger colour class has density at least one half. A missing sum translates
that class onto its complement; two missing sums differ by a period. A linear
functional separating one missing sum from the period subspace then has its
kernel in the sumset. Coordinates of this functional give the parity row.
This formalizes the argument sketched by Nutcasey in team note 650294.
The case of three or more colours remains OPEN.
Credit: @jjbaloo2023
-/

namespace OMA.R_Green53_green_53_R1_H2_R1
open scoped Pointwise

lemma missing_flips {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (self : ∀ x : G, x + x = 0) (A : Finset G)
    (hcard : Fintype.card G ≤ 2 * A.card) (v : G)
    (hv : v ∉ (↑A : Set G) + ↑A) :
    ∀ x, v + x ∈ A ↔ x ∉ A := by
  classical
  let e : G ↪ G := ⟨fun x => v + x, fun _ _ h => add_left_cancel h⟩
  have he : ∀ x, v + (v + x) = x := by
    intro x
    rw [← add_assoc, self, zero_add]
  have hsub : A.map e ⊆ Aᶜ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_compl.mpr
    intro hxA
    apply hv
    refine Set.mem_add.mpr ⟨y, hy, v + y, hxA, ?_⟩
    calc y + (v + y) = v + (y + y) := by abel
      _ = v := by rw [self, add_zero]
  have hfull : A.map e = Aᶜ := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_compl, Finset.card_map]
    have := Finset.card_le_univ A
    omega
  intro x
  constructor
  · intro hx hxA
    have hx' : v + x ∈ A.map e := Finset.mem_map.mpr ⟨x, hxA, rfl⟩
    rw [hfull] at hx'
    exact Finset.mem_compl.mp hx' hx
  · intro hx
    have hx' : x ∈ A.map e := by rw [hfull]; exact Finset.mem_compl.mpr hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx'
    change v + y = x at hyx
    rw [← hyx, he]
    exact hy

lemma module_add_self {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

set_option maxRecDepth 2048 in
lemma half_dense_functional {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] [DecidableEq G] (A : Finset G)
    (hcard : Fintype.card G ≤ 2 * A.card) :
    ∃ f : G →ₗ[ZMod 2] ZMod 2, ∀ w, f w = 0 → w ∈ (↑A : Set G) + ↑A := by
  classical
  by_cases hall : ∀ w : G, w ∈ (↑A : Set G) + ↑A
  · exact ⟨0, fun w _ => hall w⟩
  push Not at hall
  obtain ⟨v, hv⟩ := hall
  have hflip := missing_flips module_add_self A hcard v hv
  have hApos : A.Nonempty := by
    apply Finset.card_pos.mp
    have hG : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  let H : Submodule (ZMod 2) G := {
    carrier := {h | ∀ x, x + h ∈ A ↔ x ∈ A}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb x
      rw [← add_assoc, hb, ha]
    smul_mem' := by
      intro c h hh
      have hcases : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcases with rfl | rfl
      · change ∀ x, x + (0 : ZMod 2) • h ∈ A ↔ x ∈ A
        simp
      · change ∀ x, x + (1 : ZMod 2) • h ∈ A ↔ x ∈ A
        change (∀ x, x + h ∈ A ↔ x ∈ A) at hh
        simpa only [one_smul] using hh }
  have hvH : v ∉ H := by
    intro h
    obtain ⟨a, ha⟩ := hApos
    have hav : v + a ∈ A := by simpa [add_comm] using (h a).mpr ha
    exact (hflip a).mp hav ha
  obtain ⟨f, hfv, hfH⟩ := H.exists_dual_map_eq_bot_of_notMem hvH inferInstance
  refine ⟨f, ?_⟩
  intro w hw
  by_contra hmiss
  have hflipw := missing_flips module_add_self A hcard w hmiss
  have hperiod : w + v ∈ H := by
    intro x
    have heq : x + (w + v) = w + (v + x) := by abel
    rw [heq, hflipw, hflip]
    simp
  have hzero : f (w + v) = 0 := by
    have hm : f (w + v) ∈ H.map f := Submodule.mem_map.mpr ⟨w + v, hperiod, rfl⟩
    exact (Submodule.mem_bot (R := ZMod 2) (M := ZMod 2)).mp (hfH ▸ hm)
  rw [map_add, hw, zero_add] at hzero
  exact hfv hzero

lemma two_colour_functional {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] [DecidableEq G] (χ : G → Fin 2) :
    ∃ (i : Fin 2) (f : G →ₗ[ZMod 2] ZMod 2),
      ∀ w, f w = 0 → w ∈ {x | χ x = i} + {x | χ x = i} := by
  classical
  let A : Finset G := Finset.univ.filter (fun x => χ x = 0)
  let B : Finset G := Finset.univ.filter (fun x => χ x = 1)
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (χ x)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx0 := (Finset.mem_filter.mp hx).2
    have hx1 := (Finset.mem_filter.mp hy).2
    have hh : (0 : Fin 2) = 1 := hx0.symm.trans hx1
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  have hsum : A.card + B.card = Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_univ]
  by_cases hA : Fintype.card G ≤ 2 * A.card
  · obtain ⟨f, hf⟩ := half_dense_functional A hA
    refine ⟨0, f, ?_⟩
    simpa only [A, Finset.coe_filter, Finset.coe_univ, Set.sep_univ,
      Finset.mem_univ, true_and] using hf
  · have hB : Fintype.card G ≤ 2 * B.card := by omega
    obtain ⟨f, hf⟩ := half_dense_functional B hB
    refine ⟨1, f, ?_⟩
    simpa only [B, Finset.coe_filter, Finset.coe_univ, Set.sep_univ,
      Finset.mem_univ, true_and] using hf

lemma dual_as_dot (n : ℕ) (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (w : Fin n → ZMod 2) :
    f w = ∑ t : Fin n, f (Pi.single t 1) * w t := by
  have he : (∑ t : Fin n, (w t) • (Pi.single t 1 : Fin n → ZMod 2)) = w := by
    ext i
    simp [Pi.single_apply]
  calc f w = f (∑ t : Fin n, (w t) • (Pi.single t 1 : Fin n → ZMod 2)) :=
      congrArg f he.symm
    _ = ∑ t : Fin n, f (Pi.single t 1) * w t := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_smul]
      simp [smul_eq_mul, mul_comm]

theorem two_colour_parity (n : ℕ) (χ : (Fin n → ZMod 2) → Fin 2) :
    ∃ (i : Fin 2) (v : Fin n → ZMod 2) (r : Fin 1 → Fin n → ZMod 2),
      ∀ w : Fin n → ZMod 2,
        (∀ j : Fin 1, ∑ t : Fin n, r j t * w t = 0) →
          v + w ∈ {x | χ x = i} + {x | χ x = i} := by
  obtain ⟨i, f, hf⟩ := two_colour_functional χ
  refine ⟨i, 0, fun _ t => f (Pi.single t 1), ?_⟩
  intro w hw
  have hzero : f w = 0 := (dual_as_dot n f w).trans (hw 0)
  simpa only [zero_add] using hf w hzero

theorem small_colour_parity (n K : ℕ) (hK : K ≤ 2)
    (χ : (Fin n → ZMod 2) → Fin K) :
    ∃ (i : Fin K) (v : Fin n → ZMod 2) (r : Fin 1 → Fin n → ZMod 2),
      ∀ w : Fin n → ZMod 2,
        (∀ j : Fin 1, ∑ t : Fin n, r j t * w t = 0) →
          v + w ∈ {x | χ x = i} + {x | χ x = i} := by
  interval_cases K
  · exact Fin.elim0 (χ 0)
  · refine ⟨0, 0, fun _ => 0, ?_⟩
    intro w _
    rw [zero_add]
    exact Set.mem_add.mpr ⟨0, Subsingleton.elim _ _, w, Subsingleton.elim _ _, zero_add w⟩
  · exact two_colour_parity n χ


def H1 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ), 3 ≤ K → ∀ χ : 𝔽₂ n → Fin K,
    ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin (c K) → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin (c K), ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}

def H2 : Prop :=
  ∀ (n K : ℕ), K ≤ 2 → ∀ χ : 𝔽₂ n → Fin K,
    ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin 1 → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin 1, ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}

theorem main : H1 → H2 → OMA.R_Green53_green_53_R1.H2 := by
  rintro ⟨c, hc⟩ hsmall
  refine ⟨fun K => if 3 ≤ K then c K else 1, ?_⟩
  intro n K χ
  change ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin (if 3 ≤ K then c K else 1) → 𝔽₂ n),
    ∀ w : 𝔽₂ n, (∀ j : Fin (if 3 ≤ K then c K else 1), ∑ t : Fin n, r j t * w t = 0) →
      v + w ∈ {x | χ x = i} + {x | χ x = i}
  by_cases hK : 3 ≤ K
  · rw [if_pos hK]
    exact hc n K hK χ
  · rw [if_neg hK]
    exact hsmall n K (by omega) χ

theorem proved_H2 : H2 := by
  intro n K hK χ
  exact small_colour_parity n K hK χ

end OMA.R_Green53_green_53_R1_H2_R1
