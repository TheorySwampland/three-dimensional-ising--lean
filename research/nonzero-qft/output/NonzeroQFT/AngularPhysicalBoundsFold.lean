module

public import NonzeroQFT.AngularLinkOperatorReal
public import NonzeroQFT.AngularClusterNormData

/-!
# Real folded endpoints of the angular matrix element

The actual left adjoint and right translation take the real endpoint traces to
point words at the folded centers. The angular ordering margin supplies one
clearance for every height-dependent delay and every angle in the closed window.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom Set

variable {μ : FieldLaw}

/-- The physical endpoint vectors on the real bottom edge of (A43) and the positive
time and separation margin used by the two spectral estimates in (A46). -/
structure AngularPhysicalFold {i : Fin 3} (OS : Datum μ (coordinateFieldMirror i))
    {k : ℕ} (S : AngularOrderedSplit k) (j : Fin 3) (α t γ : ℝ) (left right : Hilbert OS) : Prop where
  leftWord : IsPointWord OS (S.linkedLeft i j α t) left
  rightWord : IsPointWord OS (S.linkedRight i j α t) right
  leftMargin : AngularClusterMargin i γ (S.linkedLeft i j α t)
  rightMargin : AngularClusterMargin i γ (S.linkedRight i j α t)

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "OS" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => angularOrderedLinkOperator ν p ha hw hm i j

/-- At any admissible real angle and delay, both physical outer links absorb
into the corresponding real endpoint words with their original clearance. -/
theorem angularPhysicalFold_of_margin {k : ℕ} (S : AngularOrderedSplit k) (hij : i ≠ j)
    {rL rR : ℝ} (L : AngularClusterOrbit OS i j hij S.left rL)
    (R : AngularClusterOrbit OS i j hij S.right rR) {α t γ : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) (htγ : t ≤ γ) (hαL : |α| < rL) (hαR : |α| < rR)
    (hlinks : ∀ l, γ ≤ S.linkAt i j α l i)
    (hL : AngularClusterMargin i γ (S.leftAt i j α))
    (hR : AngularClusterMargin i γ (S.rightAt i j α)) :
    AngularPhysicalFold OS S j α t γ
      ((Q S t 0 α).adjoint (L.value (-(α : ℂ)))) (Q S t 2 α (R.value α)) := by
  have hgap (l) : angularLinkDelay t l ≤ S.linkAt i j α l i :=
    (angularLinkDelay_le ht l).trans (htγ.trans (hlinks l))
  refine ⟨isPointWord_angularOrderedLinkOperator_fold_left ν p ha hw hm i j S hij α t
      (hgap 0) (fun b => hγ.trans_le (hL.1 b)) ?_,
    isPointWord_angularOrderedLinkOperator_fold_right ν p ha hw hm i j S hij α t
      (hgap 2) (fun b => hγ.trans_le (hR.1 b)) (R.right_realTrace S α hαR), ?_, ?_⟩
  · simpa only [Complex.conj_ofReal] using L.left_realTrace S α hαL
  · exact hL.add_const (S.realLink_adjoint_time_nonneg i j α t 0 (hgap 0))
  · exact hR.add_const (S.realLink_time_nonneg i j α t 2 (hgap 2))

/-- The same clearance applies simultaneously to all heights in the (A44)
schedule, once the unscaled delay is at most the common link clearance. -/
theorem angularPhysicalFold_of_height {k : ℕ} (S : AngularOrderedSplit k) (hij : i ≠ j)
    {rL rR : ℝ} (L : AngularClusterOrbit OS i j hij S.left rL)
    (R : AngularClusterOrbit OS i j hij S.right rR) {α t₀ b γ : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 < t₀) (htγ : t₀ ≤ γ) (hb : 0 ≤ b)
    (hαL : |α| < rL) (hαR : |α| < rR) (hlinks : ∀ l, γ ≤ S.linkAt i j α l i)
    (hL : AngularClusterMargin i γ (S.leftAt i j α))
    (hR : AngularClusterMargin i γ (S.rightAt i j α)) :
    let t := angularHeightDelay t₀ b
    AngularPhysicalFold OS S j α t γ
      ((Q S t 0 α).adjoint (L.value (-(α : ℂ)))) (Q S t 2 α (R.value α)) :=
  angularPhysicalFold_of_margin ν p ha hw hm i j S hij L R hγ
    (angularHeightDelay_pos ht₀ b).le
    ((angularHeightDelay_le ht₀.le (by linarith)).trans htγ) hαL hαR hlinks hL hR

/-- A sorted tuple has one positive clearance and a closed angular subwindow
on which all delayed folded endpoint estimates hold, including the vacuum case. -/
theorem exists_angularPhysicalFold_window {k : ℕ} (hij : i ≠ j) (x : Config 2 (2*k+2))
    (hx : StrictMono (fun b => x b i)) {rL rR : ℝ} (hrL : 0 < rL) (hrR : 0 < rR)
    (L : AngularClusterOrbit OS i j hij (angularOrderedSplit i x).left rL)
    (R : AngularClusterOrbit OS i j hij (angularOrderedSplit i x).right rR) :
    let S := angularOrderedSplit i x
    ∃ w γ : ℝ, 0 < w ∧ w < rL ∧ w < rR ∧ 0 < γ ∧ ∀ α ∈ Icc (-w) w,
      (∀ l, γ ≤ S.linkAt i j α l i) ∧
      ∀ {t₀ b : ℝ}, 0 < t₀ → t₀ ≤ γ → 0 ≤ b →
      let t := angularHeightDelay t₀ b
      AngularPhysicalFold OS S j α t γ
        ((Q S t 0 α).adjoint (L.value (-(α : ℂ)))) (Q S t 2 α (R.value α)) := by
  dsimp only
  obtain ⟨r, γ, hr, hγ, hmargin⟩ := exists_angularOrderedSplit_margin hij hx
  let w := min r (min rL rR / 2)
  have hwr : w ≤ r := min_le_left _ _
  have hhalf : w < min rL rR := (min_le_right _ _).trans_lt (half_lt_self (lt_min hrL hrR))
  have hwL : w < rL := hhalf.trans_le (min_le_left _ _)
  have hwR : w < rR := hhalf.trans_le (min_le_right _ _)
  refine ⟨w, γ, lt_min hr (half_pos (lt_min hrL hrR)), hwL, hwR, hγ, fun α hα => ?_⟩
  have hαw := abs_le.mpr hα
  obtain ⟨hlink, hL, hR, _⟩ := hmargin α (abs_le.mp (hαw.trans hwr))
  exact ⟨hlink, fun ht₀ htγ hb => angularPhysicalFold_of_height ν p ha hw hm i j
    (angularOrderedSplit i x) hij L R hγ ht₀ htγ hb (hαw.trans_lt hwL)
    (hαw.trans_lt hwR) hlink hL hR⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
