module

public import UniqueCFT.Lattice.Report.Design
public import UniqueCFT.Lattice.Report.Ring
import Mathlib.Tactic.Linarith

/-! Finite observations giving uniform screening on coarse cells.
The constants are chosen before the target cell's interior reading or
either exterior likelihood. Late meshes can choose independently among
the valid observation rules in each of the 98 cells of the ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D Filter Seam
open Annulus (core)
open Entropy (Pattern readPattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {D : ℕ} {a r R V η δ : ℝ}

/-- A ring cell has either a complete fixed record or a possibly
perturbed observation from a chosen design. -/
def Outcome (ν : CriticalState) (p : NormalizationTest)
    (s : Finset (Design r R)) (V η δ a : ℝ) (D : ℕ) (z : Site)
    (K : SpinConfiguration → ℝ) : Prop :=
  (∃ w : Pattern (cell D z), K = Collar.pin w) ∨
  ∃ d ∈ s, d.applies ν p V (η / 196) δ a ∧
    ∃ (S : Pattern (core d.radius a) → Law d.A) (i : d.A),
      (microscopic ν (core d.radius a)).mean
        (fun x => (d.sensor.rule ν p a (core d.radius a) x).distance (S x)) ≤ δ ∧
      K = shiftReading (D • z) (fun σ => (S (readPattern (core d.radius a) σ)).mass i)

theorem Outcome.cellFactor {s : Finset (Design r R)} {z : Site} {K : SpinConfiguration → ℝ}
    (h : Outcome ν p s V η δ a D z K)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hR : r < R) (hv : R < V) (hV : V < 1/2) (he : 0 < η) :
    CellFactor ν a r D z K (η / 196) := by
  rcases h with ⟨w, rfl⟩ | ⟨d, _, hh, S, i, hs, rfl⟩
  · exact cellFactor_pin ν ha hd hr (hR.trans (hv.trans hV)) (by positivity) z w
  · exact StableAt.cellFactor hh ha hd hr d.extent.1 (d.extent.2.trans hv.le) hV z S hs i

theorem Outcome.original {s : Finset (Design r R)} {d : Design r R}
    (h : d.applies ν p V (η / 196) δ a) (hd : d ∈ s) (hδ : 0 < δ)
    (D : ℕ) (z : Site) (i : d.A) :
    Outcome ν p s V η δ a D z (shiftReading (D • z)
      (fun σ => (d.sensor.read (normalizedMagnetization ν p a σ)).mass i)) := by
  refine Or.inr ⟨d, hd, h, d.sensor.rule ν p a (core d.radius a), i, ?_, ?_⟩
  · simpa [Law.distance] using hδ.le
  · ext σ
    simp only [shiftReading, d.sensor.rule_eq ν p h.1]

/-- A finite common list of sensors, a common positive probability floor
and a common allowed perturbation. Every fine enough lattice and each
tangent neighborhood are covered. -/
structure BlockScreen (ν : CriticalState) (p : NormalizationTest) (η : ℝ) where
  r : ℝ
  R : ℝ
  V : ℝ
  positive : 0 < r
  width : r < R
  buffer : R < V
  inside : V < 1 / 2
  choices : Finset (Design r R)
  floor : ℝ
  slack : ℝ
  lower : 0 < floor
  room : 0 < slack
  probabilities : ∀ d ∈ choices, ∀ ω i, floor ≤ (d.sensor.read ω).mass i
  tangent : ∀ μ : FieldLaw, NeBot (atField ν p μ) →
    ∃ d ∈ choices, ∀ᶠ a in atField ν p μ, d.applies ν p V (η / 196) slack a
  late : ∀ᶠ a in 𝓝[>] (0 : ℝ),
    (∃ d ∈ choices, d.applies ν p V (η / 196) slack a) ∧
    ∀ D : ℕ, a * (D : ℝ) = 1 → ScreensRing ν a r D (η / 196) η

theorem exists_blockScreen (ν : CriticalState) (p : NormalizationTest) (he : 0 < η) :
    Nonempty (BlockScreen ν p η) := by
  obtain ⟨s, hs, hb, h⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
      : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 10).and (eventually_screensRing ν he))).exists
  let r := 1 / 2 - 2 * s
  let R := 1 / 2 - s
  let V := 1 / 2 - s / 2
  have hr : 0 < r := by unfold r; linarith
  have hR : r < R := by unfold r R; linarith
  have hv : R < V := by unfold R V; linarith
  have hV : V < 1 / 2 := by unfold V; linarith
  obtain ⟨J, m, δ, hm, hd, hf, ht, ha⟩ := finite_designs ν p hr hR hv
    (show 0 < η / 196 by positivity)
  refine ⟨⟨r, R, V, hr, hR, hv, hV, J, m, δ, hm, hd, hf, ht, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, ha, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hs)] with a hp ha' hw
  exact ⟨ha', fun D hh => h a hp D hh hw r hr (by unfold r; linarith)⟩

end UniqueCFT.Report
end
