import OMAReductions.R_Erdos101_erdos_101_R21
import Mathlib.Tactic

-- Reduction Erdos101.erdos_101.R21.H2.R4 of step Erdos101.erdos_101.R21.H2
-- Credit: @JustinFleenor

/-!
# Abscissa-Injective Shear, Slope-Hinge Characterization, and Cartesian 2-Path Cube-Sum Reduction

Reduces `OMA.R_Erdos101_erdos_101_R21.H2` (vanishing density `< c * |S|⁵` of nondegenerate `K_{2,3}`
3-theta configurations of four-point lines in five-free planar sets `S : Finset ℝ²`) from abstract
`AffineSubspace ℝ ℝ²` geometry to a Cartesian 2-path cube sum over `P.offDiag` for slope-intercept
graphs `u.2 = m * u.1 + b₀` on an abscissa-injective point set `P ⊆ ℝ × ℝ`:

Unconditionally proved below:
1. `k23_card_lt_pow_five`: strict containment in `S⁵` via the diagonal 5-tuple `(x₀, x₀, x₀, x₀, x₀)`
   gives `|K_{2,3}(S)| < |S|⁵` for every nonempty `S`, unconditionally closing `1 ≤ c`.
2. `shear_inj`, `exists_shear_abscissa_inj`, and `shear_mem_line_iff_graph`: every finite `S ⊆ ℝ²`
   admits an injective horizontal shear `f_t(p) = (p 0 + t * p 1, p 1)` making first coordinates
   pairwise distinct on `P = S.image f_t` and identifying `x ∈ line[ℝ, p, q]` with the explicit
   slope-intercept graph equation `x 1 = m * (x 0 + t * x 1) + b₀`.
3. `unique_graph_of_abscissa_ne` and `hinge_ne_iff_slope_ne`: two points with distinct abscissae
   uniquely determine `(m, b₀)`, and two graphs sharing a hinge vertex `v` differ if and only if
   their slopes `l.1` and `r.1` differ.

This splits `R21.H2` into:
- `H1`: transfer of five-free `K_{2,3}` configurations on `S` to Cartesian slope-hinge `K_{2,3}`
  configurations on `(P, L₄)` under an abscissa-injective horizontal shear.
- `H2`: pointwise `4`-graph star degree bound `3 * deg_{L₄}(u) ≤ |P| - 1`, Steiner pair bound
  `12 * |L₄| ≤ |P| * (|P| - 1)`, and upper bound of Cartesian `K_{2,3}` configurations by the
  sum of cubes of 2-path fiber sizes over `P.offDiag`.
- `H3`: sub-quintic sparsity `< c * |P|⁵` (`0 < c < 1`) of the Cartesian slope-hinge 2-path cube sum
  on abscissa-injective four-point graph systems.
-/

namespace OMA.R_Erdos101_erdos_101_R21_H2_R4

open EuclideanGeometry
open scoped Classical BigOperators

/-- Transfer of five-free `K_{2,3}` four-point-line configurations on `S` to Cartesian slope-hinge
`K_{2,3}` configurations on `P = S.image f_t` under an abscissa-injective horizontal shear. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (t : ℝ),
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
    let P : Finset (ℝ × ℝ) := S.image (fun p => (p 0 + t * p 1, p 1))
    ∃ L₄ : Finset (ℝ × ℝ),
      (∀ m b0 : ℝ, (P.filter (fun u => u.2 = m * u.1 + b0)).card ≤ 4) ∧
      (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4) ∧
      ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card ≤
      ((P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        let (u, w, v1, v2, v3) := q
        u ≠ w ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
        (∀ v ∈ ({v1, v2, v3} : Finset (ℝ × ℝ)),
          u ≠ v ∧ v ≠ w ∧
          ∃ l ∈ L₄, ∃ r ∈ L₄, l.1 ≠ r.1 ∧
            u.2 = l.1 * u.1 + l.2 ∧ v.2 = l.1 * v.1 + l.2 ∧
            v.2 = r.1 * v.1 + r.2 ∧ w.2 = r.1 * w.1 + r.2))).card

/-- Star degree cap, Steiner pair bound, and Cartesian 2-path cube-sum majorization on
abscissa-injective `4`-point graph systems `(P, L₄)`. -/
def H2 : Prop :=
  ∀ P L₄ : Finset (ℝ × ℝ),
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) →
    (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4) →
    (∀ u ∈ P, 3 * (L₄.filter (fun l => u.2 = l.1 * u.1 + l.2)).card ≤ P.card - 1) ∧
    12 * L₄.card ≤ P.card * (P.card - 1) ∧
    ((P ×ˢ P ×ˢ P ×ˢ P ×ˢ P).filter (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      let (u, w, v1, v2, v3) := q
      u ≠ w ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      (∀ v ∈ ({v1, v2, v3} : Finset (ℝ × ℝ)),
        u ≠ v ∧ v ≠ w ∧
        ∃ l ∈ L₄, ∃ r ∈ L₄, l.1 ≠ r.1 ∧
          u.2 = l.1 * u.1 + l.2 ∧ v.2 = l.1 * v.1 + l.2 ∧
          v.2 = r.1 * v.1 + r.2 ∧ w.2 = r.1 * w.1 + r.2))).card ≤
    ∑ uw ∈ P.offDiag,
      (P.filter (fun v =>
        uw.1 ≠ v ∧ v ≠ uw.2 ∧
        ∃ l ∈ L₄, ∃ r ∈ L₄, l.1 ≠ r.1 ∧
          uw.1.2 = l.1 * uw.1.1 + l.2 ∧ v.2 = l.1 * v.1 + l.2 ∧
          v.2 = r.1 * v.1 + r.2 ∧ uw.2.2 = r.1 * uw.2.1 + r.2)).card ^ 3

/-- Sub-quintic sparsity (`0 < c < 1`) of the Cartesian slope-hinge 2-path cube sum on
abscissa-injective four-point graph systems. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∀ P L₄ : Finset (ℝ × ℝ),
    N ≤ P.card →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) →
    (∀ m b0 : ℝ, (P.filter (fun u => u.2 = m * u.1 + b0)).card ≤ 4) →
    (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4) →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2) →
    (∀ u ∈ P, 3 * (L₄.filter (fun l => u.2 = l.1 * u.1 + l.2)).card ≤ P.card - 1) →
    12 * L₄.card ≤ P.card * (P.card - 1) →
    ((∑ uw ∈ P.offDiag,
      (P.filter (fun v =>
        uw.1 ≠ v ∧ v ≠ uw.2 ∧
        ∃ l ∈ L₄, ∃ r ∈ L₄, l.1 ≠ r.1 ∧
          uw.1.2 = l.1 * uw.1.1 + l.2 ∧ v.2 = l.1 * v.1 + l.2 ∧
          v.2 = r.1 * v.1 + r.2 ∧ uw.2.2 = r.1 * uw.2.1 + r.2)).card ^ 3 : ℕ) : ℝ) <
    c * (P.card : ℝ) ^ 5

/-- Every horizontal shear `p ↦ (p 0 + t * p 1, p 1)` is globally injective on `ℝ²`. -/
theorem shear_inj (t : ℝ) : Function.Injective (fun p : ℝ² => (p 0 + t * p 1, p 1)) := by
  intro p q heq
  have h0 : p 0 + t * p 1 = q 0 + t * q 1 := congrArg Prod.fst heq
  have h1 : p 1 = q 1 := congrArg Prod.snd heq
  rw [h1] at h0
  have hp0 : p 0 = q 0 := by linarith
  ext i
  fin_cases i
  · exact hp0
  · exact h1

/-- Every finite set `S : Finset ℝ²` admits a horizontal shear parameter `t` making sheared
abscissae pairwise distinct across `S`. -/
theorem exists_shear_abscissa_inj (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let Bad : Finset ℝ :=
    ((S ×ˢ S).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · rw [h1] at heq
    have h0 : p 0 = q 0 := by linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · apply ht
    refine Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
    have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [hsub]
    linarith

/-- Exact equivalence between affine-line membership `x ∈ line[ℝ, p, q]` and the sheared
slope-intercept graph equation whenever `p 0 + t * p 1 ≠ q 0 + t * q 1`. -/
theorem shear_mem_line_iff_graph {t : ℝ} {p q x : ℝ²}
    (habsc : p 0 + t * p 1 ≠ q 0 + t * q 1) :
    let xp := p 0 + t * p 1
    let xq := q 0 + t * q 1
    let m := (q 1 - p 1) / (xq - xp)
    let b0 := p 1 - m * xp
    x ∈ line[ℝ, p, q] ↔ x 1 = m * (x 0 + t * x 1) + b0 := by
  intro xp xq m b0
  have hsub : xq - xp ≠ 0 := sub_ne_zero.mpr habsc.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    have h0 : (AffineMap.lineMap p q s) 0 = (1 - s) * p 0 + s * q 0 := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      ring
    have h1 : (AffineMap.lineMap p q s) 1 = (1 - s) * p 1 + s * q 1 := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      ring
    have hx_absc : (AffineMap.lineMap p q s) 0 + t * (AffineMap.lineMap p q s) 1 =
        xp + s * (xq - xp) := by
      rw [h0, h1]
      dsimp only [xp, xq]
      ring
    rw [hx_absc, h1]
    dsimp only [m, b0]
    field_simp [hsub]
    ring
  · intro hgraph
    let xx : ℝ := x 0 + t * x 1
    let s : ℝ := (xx - xp) / (xq - xp)
    refine ⟨s, ?_⟩
    have h1 : (AffineMap.lineMap p q s) 1 = x 1 := by
      have hl1 : (AffineMap.lineMap p q s) 1 = (1 - s) * p 1 + s * q 1 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      rw [hl1]
      have hgx : x 1 = m * xx + b0 := hgraph
      rw [hgx]
      dsimp only [s, m, b0]
      field_simp [hsub]
      ring
    have hcomb : (AffineMap.lineMap p q s) 0 + t * (AffineMap.lineMap p q s) 1 =
        x 0 + t * x 1 := by
      have hl0 : (AffineMap.lineMap p q s) 0 = (1 - s) * p 0 + s * q 0 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      have hl1 : (AffineMap.lineMap p q s) 1 = (1 - s) * p 1 + s * q 1 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      have hlin : (1 - s) * p 0 + s * q 0 + t * ((1 - s) * p 1 + s * q 1) =
          (1 - s) * xp + s * xq := by
        dsimp only [xp, xq]
        ring
      rw [hl0, hl1, hlin]
      change (1 - s) * xp + s * xq = xx
      dsimp only [s]
      field_simp [hsub]
      ring
    rw [h1] at hcomb
    have h0 : (AffineMap.lineMap p q s) 0 = x 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Two points in `ℝ × ℝ` with distinct first coordinates uniquely determine the slope-intercept
parameters `(m, b₀)` of any graph passing through both. -/
theorem unique_graph_of_abscissa_ne {u v l1 l2 : ℝ × ℝ} (hx : u.1 ≠ v.1)
    (hu1 : u.2 = l1.1 * u.1 + l1.2) (hv1 : v.2 = l1.1 * v.1 + l1.2)
    (hu2 : u.2 = l2.1 * u.1 + l2.2) (hv2 : v.2 = l2.1 * v.1 + l2.2) :
    l1 = l2 := by
  have hdiff : (l1.1 - l2.1) * (u.1 - v.1) = 0 := by linarith
  have hm : l1.1 = l2.1 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) hx
  have hb : l1.2 = l2.2 := by
    rw [hm] at hu1
    linarith
  exact Prod.ext hm hb

/-- Two slope-intercept graphs sharing a common hinge vertex `v` are distinct if and only if
their slopes differ. -/
theorem hinge_ne_iff_slope_ne {v l r : ℝ × ℝ}
    (hl : v.2 = l.1 * v.1 + l.2) (hr : v.2 = r.1 * v.1 + r.2) :
    l ≠ r ↔ l.1 ≠ r.1 := by
  constructor
  · intro hne hslope
    apply hne
    refine Prod.ext hslope ?_
    rw [hslope] at hl
    linarith
  · intro hslope heq
    exact hslope (congrArg Prod.fst heq)

/-- Unconditional strict quintic bound `|K_{2,3}(S)| < |S|⁵` for every nonempty `S : Finset ℝ²`,
eliminating the entire regime `1 ≤ c`. -/
theorem k23_card_lt_pow_five {S : Finset ℝ²} (hS : 1 ≤ S.card) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card < S.card ^ 5 := by
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hmem : (x0, x0, x0, x0, x0) ∈ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S := by
    simp [hx0]
  have hnot : (x0, x0, x0, x0, x0) ∉
      (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c']) := by
    simp
  have hssub :
      (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c']) ⊂ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨(x0, x0, x0, x0, x0), hmem, hnot⟩
  have hprod : (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).card = S.card ^ 5 := by
    simp [Finset.card_product]
    ring
  exact hprod ▸ Finset.card_lt_card hssub

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R21.H2 := by
  intro h1 h2 h3 c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS1 _ => ?_⟩
    have hlt := (Nat.cast_lt (α := ℝ)).mpr (k23_card_lt_pow_five hS1)
    push_cast at hlt
    have hpow_pos : (0 : ℝ) ≤ (S.card : ℝ) ^ 5 := by positivity
    exact hlt.trans_le (by nlinarith)
  · obtain ⟨N, hsparse⟩ := h3 c hc (lt_of_not_ge hc1)
    refine ⟨N, fun S hN h5 => ?_⟩
    obtain ⟨t, habsc⟩ := exists_shear_abscissa_inj S
    let ft : ℝ² → ℝ × ℝ := fun p => (p 0 + t * p 1, p 1)
    let P : Finset (ℝ × ℝ) := S.image ft
    have hPcard : P.card = S.card := Finset.card_image_of_injective S (shear_inj t)
    have hP_absc : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1 := by
      intro u hu v hv huv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      have hpq : p ≠ q := fun h => huv (h ▸ rfl)
      exact habsc p hp q hq hpq
    obtain ⟨L₄, hcap4, hL4_four, htrans⟩ := h1 S t h5 habsc
    obtain ⟨hstar, hsteiner, hcube⟩ := h2 P L₄ hP_absc hL4_four
    have huniq : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
          u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
          u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2 :=
      fun u hu v hv huv _ _ _ _ hu1 hv1 hu2 hv2 =>
        unique_graph_of_abscissa_ne (hP_absc u hu v hv huv) hu1 hv1 hu2 hv2
    have hsum_lt := hsparse P L₄ (hPcard.symm ▸ hN) hP_absc hcap4 hL4_four huniq hstar hsteiner
    have hchain_nat := htrans.trans hcube
    have hchain_real := (Nat.cast_le (α := ℝ)).mpr hchain_nat
    rw [hPcard] at hsum_lt
    exact hchain_real.trans_lt hsum_lt

end OMA.R_Erdos101_erdos_101_R21_H2_R4
