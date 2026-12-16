module

public import UniqueCFT.Conformal.Radial.ShellSum
public import UniqueCFT.Conformal.Radial.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear coordinates on all observables with convergent sphere
readings. The construction includes every rapidly localized sum.
Labels below zero give the zero level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open Module.End

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

def resolved : Submodule ℝ (Ambient μ) where
  carrier := {x | ∀ d : ℝ, ∃ u, HasCoordinate hs d x u}
  zero_mem' d := ⟨0,by simp [HasCoordinate]⟩
  add_mem' := by
    intro x y hx hy d
    obtain ⟨u,hu⟩ := hx d
    obtain ⟨v,hv⟩ := hy d
    exact ⟨u+v,hu.add hv⟩
  smul_mem' := by
    intro c x hx d
    obtain ⟨u,hu⟩ := hx d
    exact ⟨c • u,hu.smul c⟩

theorem coordinate_level (d r : ℝ) (x : Ambient μ) : coordinate hs d r x ∈ level hs d := by
  rw [coordinate_apply]
  exact (level hs d).smul_mem _ (mem_eigenspace_iff.mpr
    (CompactBound.proj_eigen (S hs 1) d (shell hs r x)))

theorem HasCoordinate.in_level {hs : IsScaleCovariant μ Δ} {x : Ambient μ} {u : Space μ}
    (h : HasCoordinate hs d x u) : u ∈ level hs d :=
  ((S hs 1).isClosed_eigenspace (exp (-d))).mem_of_tendsto h
    (Eventually.of_forall fun r => coordinate_level hs d r x)

def reading (d : ℝ) : resolved hs →ₗ[ℝ] level hs d where
  toFun x := ⟨(x.property d).choose,(x.property d).choose_spec.in_level⟩
  map_add' x y := Subtype.ext (((x+y).property d).choose_spec.unique
    ((x.property d).choose_spec.add (y.property d).choose_spec))
  map_smul' c x := Subtype.ext (((c • x).property d).choose_spec.unique
    ((x.property d).choose_spec.smul c))

theorem reading_spec (d : ℝ) (x : resolved hs) :
    HasCoordinate hs d x.val (reading hs d x).val := (x.property d).choose_spec

include hμ in
theorem negative_level (hd : d < 0) {u : Space μ} (hu : u ∈ level hcf.1 d) : u = 0 := by
  by_contra hn
  have he : S hcf.1 1 u = exp (-d) • u := mem_eigenspace_iff.mp hu
  exact (Real.one_lt_exp_iff.mpr (neg_pos.mpr hd)).not_ge (eigen_bounds hμ hcf hn he).2

include hμ in
theorem negative_coordinate (hd : d < 0) (x : Ambient μ) : HasCoordinate hcf.1 d x 0 :=
  tendsto_const_nhds.congr (fun R => (negative_level hμ hcf hd (coordinate_level hcf.1 d R x)).symm)

def Rapid (f : ℕ → Ambient μ) : Prop :=
  (∀ j, f j ∈ localSpace μ (inside (packetRadius j))) ∧
    ∀ N : ℕ, Summable (fun j => packetRadius j ^ N * ‖f j‖)

theorem Rapid.sum {f : ℕ → Ambient μ} (h : Rapid f) : Summable f :=
  base_summable packetRadius_one (h.2 0)

theorem Rapid.weight {f : ℕ → Ambient μ} (h : Rapid f) (d : ℝ) :
    Summable (fun j => packetRadius j ^ d * ‖f j‖) := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  exact weight_summable packetRadius_one (h.2 n) hn.le

include hμ in
theorem resolved_sum {f : ℕ → Ambient μ} (hf : Rapid f) :
    (∑' i, f i) ∈ resolved hcf.1 := by
  intro d
  rcases lt_or_ge d 0 with hd|hd
  · exact ⟨0,negative_coordinate hμ hcf hd _⟩
  exact ⟨_,coordinate_series hμ hcf hd packetRadius_one hf.1 (hf.weight d)⟩

include hμ in
theorem resolved_local {r : ℝ} (hr : 0 < r) {x : Ambient μ}
    (hx : x ∈ localSpace μ (inside r)) : x ∈ resolved hcf.1 :=
  fun d => ⟨_,coordinate_local hμ hcf d hr hx⟩

end UniqueCFT.Radial
end
