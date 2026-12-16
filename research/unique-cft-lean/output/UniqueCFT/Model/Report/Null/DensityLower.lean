module

public import UniqueCFT.Model.Report.Null.LowerTransport
public import UniqueCFT.Model.Report.Null.LowerFixed
public import UniqueCFT.Model.Report.Null.LowMode
public import UniqueCFT.Model.Report.Null.CubeReading
public import UniqueCFT.Lattice.Report.Null.StationaryLaw
import Mathlib.Tactic.NormNum

/-! A centered symmetric tangent density of a stationary coefficient
arc has no energy below three. At three the marked transfer fixes the
reading after multiplication by the volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ d : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
variable {hμ hcf h hs hk hf hL hr hn}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report B D q))
    {V I : Arc.Local A P.menu.A} {u : A ⊗[ℝ] Space P.menu.A}
    (hi : I ∈ Resampling.extended B w a q)
    (hV : Arc.Ratio w a V u)
    (hT : Arc.Ratio w a
      (Arc.transported n (Arc.Posterior.reverse w a q (Arc.report B D q)) V I) u)

include M ho hp hs' hq S hi hV hT

theorem LevelFamily.density_lower
    (hflip : V = (tableSpin P.menu.flip).baseChange A V)
    (hG : ∀ g, V = (Cube.action.reading M.act g).baseChange A V)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
      P.menu.flip (M.act Cube.negative) ℓ) (hz : ℓ V = 0)
    (d : ℝ) (hd : d < 3) : (F.marker d).L V = 0 := by
  rcases le_or_gt d 1 with he|he
  · have hS := S.quotient_spin_energy ho (F.invisible d) (F.reverse d) hp hs'
    refine low_even hμ hcf h hs hk hf hL hr hn (F.marker d) (F.normalized d)
      hS hflip.symm he ℓ hℓ.unit ?_ ?_ hz
    · intro x
      rw [F.reverse,hℓ.invariant]
    intro y
    exact hℓ.kill _ (by rw [← F.invisible d]; exact LinearMap.mem_range_self _ y)
  exact lower_fixed_zero hμ hcf h hs hk hf hL hr hn (F.marker d) hd _
    (mark_reading_energy hμ hcf h hs hk hf hL hr hn (F.marker d) (F.normalized d) M ho
      (F.invisible d) (F.reverse d) hp hs' hq S V hflip hG)
    (F.transport_value M ho hp hs' hq S hi hV hT (zero_lt_one.trans he) hd.le)

theorem LevelFamily.density_three :
    levelProject hμ hcf A 3 ((F.marker 3).L V) =
      (n:A)^3 • levelProject hμ hcf A 3 ((F.marker 3).C ((F.marker 3).L V)) :=
  F.transport_value M ho hp hs' hq S hi hV hT (by norm_num) le_rfl

end UniqueCFT.Report.Null
end
