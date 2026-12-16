module

public import UniqueCFT.Lattice.Report.Orbit
public import UniqueCFT.Lattice.Report.Response.Block.Compact

/-! A convergence criterion on an actual trajectory of admissible
letter laws. It tests only finite-dimensional probabilities. In
particular, weak convergence of the whole random table suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open MeasureTheory Filter QFTModel.Ising3D
open Response.Block (entries Table U)
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r : ℝ}

def law (O : Orbit P s n) (m k : ℕ) : Law (Table m P.menu.A) :=
  (entries (O.state k).copies m).law ν.val

/-- For each fixed finite table every atom has a limiting probability.
The block widths here refer to numbers of letters, not lattice sites. -/
def Converges (O : Orbit P s n) : Prop :=
  ∀ m : ℕ, ∀ x : Table m P.menu.A, ∃ a : ℝ,
    Tendsto (fun k => (O.law m k).mass x) atTop (𝓝 a)

variable {O : Orbit P s n}

theorem Converges.mean (h : O.Converges) (m : ℕ) (f : Table m P.menu.A → ℝ) :
    ∃ a : ℝ, Tendsto (fun k => (O.law m k).mean f) atTop (𝓝 a) := by
  choose a ha using h m
  exact ⟨∑ x, a x * f x, tendsto_finsetSum _ fun x _ => (ha x).mul_const (f x)⟩

theorem Converges.prediction (h : O.Converges) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ f : RealTest, ∃ a : ℝ, Tendsto
      (fun k => (O.law m k).mean (fun x =>
        Real.cos ((Real.sqrt ((O.state k).second m))⁻¹ * U m f P.menu.mark x))) atTop (𝓝 a) := by
  obtain ⟨c,_,hc,_,hu⟩ := P.second_bounds hr hf
  filter_upwards [hu,eventually_gt_atTop 0] with m hm hp f
  obtain ⟨a,ha⟩ := h.mean m (fun x => (U m p.test P.menu.mark x)^2)
  change Tendsto (fun k => (O.state k).second m) atTop (𝓝 a) at ha
  have hpos : 0 < a := lt_of_lt_of_le (by positivity : 0 < c/(m:ℝ)^2)
    (ge_of_tendsto ha (.of_forall fun k => (hm _ (O.state k)).1))
  have ht := ha.sqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne'
  choose b hb using h m
  refine ⟨∑ x, b x * Real.cos ((Real.sqrt a)⁻¹ * U m f P.menu.mark x),?_⟩
  exact tendsto_finsetSum _ fun x _ =>
    (hb x).mul ((Real.continuous_cos.tendsto _).comp (ht.mul_const (U m f P.menu.mark x)))

section Weak

variable [MeasurableSpace P.menu.A]

def tableLaw (O : Orbit P s n) (k : ℕ) : ProbabilityMeasure (Site → P.menu.A) :=
  ⟨Instrument.table (O.state k).copies ν.val, inferInstance⟩

variable [MeasurableSingletonClass P.menu.A] [TopologicalSpace P.menu.A]
    [DiscreteTopology P.menu.A] [OpensMeasurableSpace (Site → P.menu.A)]

theorem converges_of_weak {ρ : ProbabilityMeasure (Site → P.menu.A)}
    (h : Tendsto O.tableLaw atTop (𝓝 ρ)) : O.Converges := by
  intro m x
  let I := Seam.cell m 0
  let F : (Site → P.menu.A) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => ({x} : Set (Table m P.menu.A)).indicator (fun _ => (1:ℝ)) (I.restrict y))
      ((show Continuous (({x} : Set (Table m P.menu.A)).indicator (fun _ => (1:ℝ))) from
        continuous_of_discreteTopology).comp (Finset.continuous_restrict I))
      1 (fun y => by simp [Set.indicator]; split <;> simp)
  have he (k : ℕ) : (∫ y, F y ∂(O.tableLaw k).toMeasure) = (O.law m k).mass x := by
    change (∫ y, (cylinder (α := fun _ : Site => P.menu.A) I {x}).indicator (fun _ => (1:ℝ)) y
      ∂Instrument.table (O.state k).copies ν.val) = _
    have hc : MeasurableSet (cylinder (α := fun _ : Site => P.menu.A) I {x}) :=
      (measurableSet_singleton x).preimage (Finset.measurable_restrict I)
    rw [integral_indicator hc,
      setIntegral_const,smul_eq_mul,mul_one,Instrument.table_cylinder]
    rfl
  exact ⟨_,(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F).congr he⟩

end Weak
end UniqueCFT.Report.Orbit
end
