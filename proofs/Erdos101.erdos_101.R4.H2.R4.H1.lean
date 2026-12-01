import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4
import Mathlib.Tactic

/-!
# Step Erdos101.erdos_101.R4.H2.R4.H1
Credit: @JustinFleenor
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4.H1 := by
  intro η hη
  let M : ℕ := ⌈1 / η⌉₊ + 1
  have hM_pos : 0 < M := by positivity
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let c : ℝ := min (η / (M : ℝ)) (η ^ 2 / (M : ℝ))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, M, ?_⟩
  intro V V0 V1 V2 V3 hVN _ _ h1s _ _ d01 d02 d03 _ _ _ c0 _ _ _ A hA hdeg _
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let d0 : ℕ := ⌈η * (V.card : ℝ)⌉₊
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by
    have : 0 < V.card := lt_of_lt_of_le hM_pos hVN
    exact_mod_cast this
  have hd0_ge_real : η * (V.card : ℝ) ≤ (d0 : ℝ) := Nat.le_ceil _
  have hd0_pos : 0 < d0 := Nat.ceil_pos.mpr (by positivity)
  have h1_le_ηM : (1 : ℝ) ≤ η * (M : ℝ) := by
    have hlt : (1 / η : ℝ) < (M : ℝ) := by
      dsimp only [M]
      push_cast
      have := Nat.le_ceil (1 / η)
      linarith
    have := (div_lt_iff₀ hη).mp hlt
    linarith
  have hV0_pos : 0 < V0.card := by
    have hMN : (M : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVN
    have h1_le_V0 : (1 : ℝ) ≤ (V0.card : ℝ) := by
      calc
        (1 : ℝ) ≤ η * (M : ℝ) := h1_le_ηM
        _ ≤ η * (V.card : ℝ) := mul_le_mul_of_nonneg_left hMN hη.le
        _ ≤ (V0.card : ℝ) := c0
    exact_mod_cast (show (1 : ℕ) ≤ V0.card by exact_mod_cast h1_le_V0)
  let bucket : ℕ → Finset ℝ² :=
    fun k => V0.filter (fun p => d0 * 2 ^ k ≤ deg p ∧ deg p < 2 * (d0 * 2 ^ k))
  have hcover : V0 ⊆ (Finset.range M).biUnion bucket := by
    intro p hp
    have hpU : p ∈ V0 ∪ V1 ∪ V2 ∪ V3 :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
    have hge_real : η * (V.card : ℝ) ≤ (deg p : ℝ) := hdeg p hpU
    have hd0_le : d0 ≤ deg p := Nat.ceil_le.mpr hge_real
    have hdeg_le_V : deg p ≤ V.card := by
      have hle1 : deg p ≤ V1.card :=
        OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d01
          (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1⟩) hp
      exact hle1.trans (Finset.card_le_card h1s)
    let q : ℕ := deg p / d0
    have hq_pos : 0 < q := Nat.div_pos hd0_le hd0_pos
    have hq_le_M : q ≤ M := by
      have hV_le_Md0 : (V.card : ℝ) ≤ (M : ℝ) * (d0 : ℝ) := by
        calc
          (V.card : ℝ) = 1 * (V.card : ℝ) := by ring
          _ ≤ (η * (M : ℝ)) * (V.card : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le_ηM hV_pos.le
          _ = (M : ℝ) * (η * (V.card : ℝ)) := by ring
          _ ≤ (M : ℝ) * (d0 : ℝ) :=
              mul_le_mul_of_nonneg_left hd0_ge_real hM_real.le
      have hnat_le : deg p ≤ M * d0 := by
        have h1 : (deg p : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hdeg_le_V
        exact_mod_cast h1.trans hV_le_Md0
      exact Nat.div_le_of_le_mul (by linarith)
    let k : ℕ := Nat.log 2 q
    have hpow_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq_pos.ne'
    have hlt_pow : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hk_lt_M : k < M := by
      have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hlo : d0 * 2 ^ k ≤ deg p := by
      calc
        d0 * 2 ^ k ≤ d0 * q := Nat.mul_le_mul_left d0 hpow_le
        _ ≤ deg p := Nat.mul_div_le (deg p) d0
    have hhi : deg p < 2 * (d0 * 2 ^ k) := by
      have hdiv_mod : d0 * q + deg p % d0 = deg p := Nat.div_add_mod (deg p) d0
      have hmod_lt : deg p % d0 < d0 := Nat.mod_lt (deg p) hd0_pos
      have hq1_le : q + 1 ≤ 2 * 2 ^ k := by
        rw [pow_succ'] at hlt_pow
        omega
      calc
        deg p = d0 * q + deg p % d0 := hdiv_mod.symm
        _ < d0 * q + d0 := by omega
        _ = d0 * (q + 1) := by ring
        _ ≤ d0 * (2 * 2 ^ k) := Nat.mul_le_mul_left d0 hq1_le
        _ = 2 * (d0 * 2 ^ k) := by ring
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_M,
      Finset.mem_filter.mpr ⟨hp, hlo, hhi⟩⟩
  have hsum_ge : V0.card ≤ ∑ k ∈ Finset.range M, (bucket k).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image (Finset.range M) (fun k => (bucket k).card) ⟨0, Finset.mem_range.mpr hM_pos⟩
  have hM_mul_ge : V0.card ≤ M * (bucket k).card := by
    calc
      V0.card ≤ ∑ j ∈ Finset.range M, (bucket j).card := hsum_ge
      _ ≤ ∑ _j ∈ Finset.range M, (bucket k).card := Finset.sum_le_sum fun j hj => hk_max j hj
      _ = M * (bucket k).card := by simp
  have hBk_pos : 0 < (bucket k).card := by
    by_contra h0
    have hz : (bucket k).card = 0 := by omega
    rw [hz, mul_zero] at hM_mul_ge
    omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hBk_pos
  obtain ⟨hp0V0, hp0_lo, _⟩ := Finset.mem_filter.mp hp0
  let D : ℕ := d0 * 2 ^ k
  have hD_ge_d0 : d0 ≤ D := by
    dsimp only [D]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact Nat.le_mul_of_pos_right d0 this
  have hD_ge_real : η * (V.card : ℝ) ≤ (D : ℝ) :=
    hd0_ge_real.trans (by exact_mod_cast hD_ge_d0)
  have hD_le1 : D ≤ V1.card :=
    hp0_lo.trans (OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d01
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1⟩) hp0V0)
  have hD_le2 : D ≤ V2.card :=
    hp0_lo.trans (OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d02
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1⟩) hp0V0)
  have hD_le3 : D ≤ V3.card :=
    hp0_lo.trans (OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part d03
      (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.2⟩) hp0V0)
  have hBcard_real : (η / (M : ℝ)) * (V.card : ℝ) ≤ ((bucket k).card : ℝ) := by
    have hcast : (V0.card : ℝ) ≤ (M : ℝ) * ((bucket k).card : ℝ) := by exact_mod_cast hM_mul_ge
    have hηV_le : η * (V.card : ℝ) ≤ (M : ℝ) * ((bucket k).card : ℝ) := c0.trans hcast
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_real]
    linarith
  have hc_le1 : c ≤ η / (M : ℝ) := min_le_left _ _
  have hc_le2 : c ≤ η ^ 2 / (M : ℝ) := min_le_right _ _
  refine ⟨bucket k, D, Finset.filter_subset _ V0, ?_, hD_ge_real, hD_le1, hD_le2, hD_le3, ?_, ?_⟩
  · calc
      c * (V.card : ℝ) ≤ (η / (M : ℝ)) * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le1 hV_pos.le
      _ ≤ ((bucket k).card : ℝ) := hBcard_real
  · calc
      c * (V.card : ℝ) ^ 2 ≤ (η ^ 2 / (M : ℝ)) * (V.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg _)
      _ = ((η / (M : ℝ)) * (V.card : ℝ)) * (η * (V.card : ℝ)) := by ring
      _ ≤ ((bucket k).card : ℝ) * (D : ℝ) :=
          mul_le_mul hBcard_real hD_ge_real (by positivity) (by positivity)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
