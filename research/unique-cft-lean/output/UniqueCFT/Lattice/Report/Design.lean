module

public import UniqueCFT.Lattice.Report.MeshCover
public import UniqueCFT.Lattice.Report.Robust

/-! A finite menu of field sensors. The probability floor and permitted
perturbation are common to all choices. One choice works on a full
neighborhood of each actual tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter
open scoped Classical Topology

/-- A fixed recipe read on one allowed inner cube. -/
structure Design (r R : ℝ) where
  A : Type
  [finite : Fintype A]
  sensor : Sensor A
  radius : ℝ
  extent : radius ∈ Set.Icc r R
  floor : ℝ
  pos : 0 < floor
  lower : ∀ ω i, floor ≤ (sensor.read ω).mass i
  slack : ℝ
  room : 0 < slack

attribute [instance] Design.finite

variable {r R V ε δ η : ℝ} {ν : CriticalState} {p : NormalizationTest}

def Design.applies (ν : CriticalState) (p : NormalizationTest) (V ε δ : ℝ)
    (D : Design r R) (a : ℝ) : Prop :=
  StableAt ν p D.radius V ε δ a D.sensor

private theorem common_lower {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 < f i) (s : Finset ι) :
    ∃ c > 0, ∀ i ∈ s, c ≤ f i := by
  by_cases h : s.Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image s f h
    exact ⟨f i, hf i, hi⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨1, zero_lt_one, by simp⟩

theorem Design.weaken {D : Design r R} {a : ℝ}
    (h : D.applies ν p V ε δ a) (he : η ≤ δ) : D.applies ν p V ε η a :=
  ⟨h.1, fun S hs => h.2 S (hs.trans he)⟩

/-- Compactness is used only after obtaining a strict positive tolerance
for each tangent. -/
theorem finite_designs_of_tangent (ν : CriticalState) (p : NormalizationTest)
    (Q : Design r R → Prop)
    (h : ∀ μ : FieldLaw, NeBot (atField ν p μ) → ∃ D : Design r R, Q D ∧
      ∀ᶠ a in atField ν p μ, D.applies ν p V ε D.slack a) :
    ∃ (s : Finset (Design r R)) (m δ : ℝ), 0 < m ∧ 0 < δ ∧
      (∀ D ∈ s, Q D ∧ ∀ ω i, m ≤ (D.sensor.read ω).mass i) ∧
      (∀ μ : FieldLaw, NeBot (atField ν p μ) →
        ∃ D ∈ s, ∀ᶠ a in atField ν p μ, D.applies ν p V ε δ a) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ D ∈ s, D.applies ν p V ε δ a := by
  obtain ⟨s, hs, ht⟩ := finite_mesh_cover ν p
    (fun D : {D // Q D} => D.val.applies ν p V ε D.val.slack) (by
      intro μ hμ
      obtain ⟨D, hd, ha⟩ := h μ hμ
      exact ⟨⟨D,hd⟩, ha⟩)
  obtain ⟨m, hm, hfloor⟩ := common_lower (fun D : {D // Q D} => D.val.floor)
    (fun D => D.val.pos) s
  obtain ⟨δ, hδ, hroom⟩ := common_lower (fun D : {D // Q D} => D.val.slack)
    (fun D => D.val.room) s
  refine ⟨s.image Subtype.val, m, δ, hm, hδ, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨d.property, fun ω i => (hfloor d hd).trans (d.val.lower ω i)⟩
  · intro μ hμ
    obtain ⟨d, hd, hh⟩ := hs μ hμ
    exact ⟨d.val, Finset.mem_image_of_mem _ hd, hh.mono fun _ ha =>
      Design.weaken ha (hroom d hd)⟩
  · filter_upwards [ht] with a ha
    obtain ⟨d, hd, hh⟩ := ha
    exact ⟨d.val, Finset.mem_image_of_mem _ hd, Design.weaken hh (hroom d hd)⟩

theorem finite_designs (ν : CriticalState) (p : NormalizationTest)
    (hr : 0 < r) (hR : r < R) (hV : R < V) (he : 0 < ε) :
    ∃ (s : Finset (Design r R)) (m δ : ℝ), 0 < m ∧ 0 < δ ∧
      (∀ D ∈ s, ∀ ω i, m ≤ (D.sensor.read ω).mass i) ∧
      (∀ μ : FieldLaw, NeBot (atField ν p μ) →
        ∃ D ∈ s, ∀ᶠ a in atField ν p μ, D.applies ν p V ε δ a) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ D ∈ s, D.applies ν p V ε δ a := by
  have h : ∀ μ : FieldLaw, NeBot (atField ν p μ) → ∃ D : Design r R, True ∧
      ∀ᶠ a in atField ν p μ, D.applies ν p V ε D.slack a := by
    intro μ hμ
    obtain ⟨u, hu, A, hA, F, ⟨m, hm, hfloor⟩, δ, hδ, hs⟩ :=
      exists_robust ν p μ hr hR hV he
    exact ⟨⟨A, F, u, hu, m, hm, hfloor, δ, hδ⟩, trivial, hs⟩
  simpa only [true_and] using finite_designs_of_tangent ν p (fun _ => True) h

end UniqueCFT.Report
end
