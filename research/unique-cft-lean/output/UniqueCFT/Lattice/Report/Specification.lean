module

public import UniqueCFT.Lattice.Report.RatioDecay
public import UniqueCFT.Lattice.Report.Block
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A pointwise continuous specification for a genuine table of coarse
letters. The result holds on every exterior assignment, and the kernel
agrees with the true conditional probability almost surely. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open Annulus (core)
open Entropy (Pattern readPattern)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {D : ℕ} {a r ε : ℝ}
    {A : Type*} [Fintype A] {K : Site → Instrument A} {i : Site}

theorem ExteriorBox.eventually_contains (s : ExteriorBox i) (n : ℕ) :
    ∀ᶠ j in atTop, (around i n).erase i ⊆ s.cells j := by
  have h : ∀ᶠ j in atTop, ∀ z ∈ (around i n).erase i, z ∈ s.cells j := by
    apply (eventually_all_finset _).mpr
    intro z hz
    obtain ⟨m, hm⟩ := s.covers z (Finset.mem_erase.mp hz).1
    exact (eventually_ge_atTop m).mono fun j hj => s.mono hj hm
  exact h.mono fun _ hj _ hz => hj _ hz

namespace Instrument

theorem Admissible.screens (hK : Admissible ν a r D ε K)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hr' : r < 1/2) (he : 0 ≤ ε)
    (h : ScreensRing ν a r D ε Reach.rate) (s : ExteriorBox i) (c : A) :
    Screens K ν.val s c := by
  intro δ hδ
  obtain ⟨m, hm, hf⟩ := (K i).floor c
  have ht : Tendsto (fun n : ℕ => 216 * (2 : ℝ)^6 * (3/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul (216 * (2 : ℝ)^6)
  obtain ⟨n, hn, hb⟩ := ((hK.geometric ha hd hr hr' he h i c hm hf).and
    (ht.eventually_le_const (mul_pos hm hδ))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (s.eventually_contains n)
  refine ⟨N, fun j hj k hk x b => ?_⟩
  apply le_of_mul_le_mul_left _ hm
  exact (hn _ _ (s.avoids j) (s.avoids k) (hN j hj) (hN k hk) x x (fun _ _ => rfl) b).trans hb

/-- Translate a single observation kernel without changing the source
configuration used at any other site. -/
def move (F : Instrument A) (d : Site) : Instrument A where
  sites := translate d F.sites
  kernel σ := F.kernel (fun x => σ (x+d))
  locality b := (F.locality b).shift d

def copies (D : ℕ) (F : Instrument A) (z : Site) : Instrument A := F.move (D • z)

end Instrument

namespace BlockScreen

/-- Every valid perturbed rule produces a continuous single-site
conditional law, with any exhaustion of the exterior. -/
theorem late_screens (P : BlockScreen ν p Reach.rate) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ D : ℕ, b * (D : ℝ) = 1 →
      (∃ d ∈ P.choices, d.applies ν p P.V (Reach.rate / 196) P.slack b) ∧
      ∀ d ∈ P.choices, d.applies ν p P.V (Reach.rate / 196) P.slack b →
        ∀ S : Pattern (core d.radius b) → Law d.A,
          (microscopic ν (core d.radius b)).mean
            (fun x => (d.sensor.rule ν p b (core d.radius b) x).distance (S x)) ≤ P.slack →
          ∀ i : Site, ∀ s : ExteriorBox i, ∀ c : d.A,
            Instrument.Screens (Instrument.copies D (Instrument.onPattern S)) ν.val s c := by
  filter_upwards [self_mem_nhdsWithin, P.late] with b hb ht D hd
  refine ⟨ht.1, ?_⟩
  intro d _ hh S hs i s c
  have hk : Instrument.Admissible ν b P.r D (Reach.rate / 196)
      (Instrument.copies D (Instrument.onPattern S)) :=
    fun z u => StableAt.cellFactor hh hb hd P.positive d.extent.1
      (d.extent.2.trans P.buffer.le) P.inside z S hs u
  exact hk.screens hb hd P.positive (P.width.trans (P.buffer.trans P.inside))
    (by have := Reach.rate_pos; positivity) (ht.2 D hd) s c

end BlockScreen
end UniqueCFT.Report
end
