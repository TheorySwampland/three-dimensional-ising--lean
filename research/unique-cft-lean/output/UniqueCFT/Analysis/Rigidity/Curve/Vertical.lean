module

public import UniqueCFT.Analysis.Rigidity.Curve.Test
public import UniqueCFT.Analysis.Rigidity.Curve.Along
public import UniqueCFT.Analysis.Rigidity.Curve.Stationary
public import UniqueCFT.Analysis.Rigidity.Curve.Project

/-! Selection in a cylinder over a smaller parameter space. A
strict quadratic width test bounds the last coordinate and supplies
a positive-degree factor for the polynomial root query. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Filter Set Polynomial SignType
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {L : E →L[ℝ] ℝ}

theorem polynomial (hE : SignSelect E) (p : ι → E → ℝ[X]) (k : ι → SignType)
    (hp : ∀ i, MonicFamily (p i))
    (hguard : ∃ i, k i = -1 ∧ ∀ y, p i y = X^2-C ((L y)^2))
    (hx : ∃ᶠ z in 𝓝 ((0:E),(0:ℝ)), ∀ i, sign ((p i z.1).eval z.2) = k i) :
    ∃ δ : ℝ → E × ℝ, AnalyticAt ℝ δ 0 ∧ δ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, sign ((p i (δ t).1).eval (δ t).2) = k i := by
  have hc := fun i => (hp i).analytic
  have hn (i : ι) : ∃ d : ℕ, ∀ y, (p i y).natDegree ≤ d := by
    obtain ⟨d,hd⟩ := (hp i).degree
    exact ⟨d,fun y => (hd y).le⟩
  obtain ⟨F,hF,hN,hz,h₀,h⟩ := stationary p k hc (fun i => (hp i).degree)
    (fun i => (hp i).monic) hguard (fun i => (hp i).central)
  obtain ⟨s,hs,he⟩ := project p k hc hn F hF hN hz
  have ht : Tendsto Prod.fst (𝓝 ((0:E),(0:ℝ))) (𝓝 0) := continuous_fst.tendsto _
  have hh : ∃ᶠ y in 𝓝 (0:E),
      ∃ t : ℝ, (F y).eval t = 0 ∧ ∀ i, sign ((p i y).eval t) = k i :=
    ht.frequently (hx.mono fun z hu => h z.1 ⟨z.2,hu⟩)
  obtain ⟨γ,hγ,hγ₀,hh'⟩ := hE.invariant s hs he hh
  obtain ⟨d,hd⟩ := hN
  exact lift_along (fun i => ⟨hc i,hn i⟩) ⟨hF,d,fun y => (hd y).le⟩
    hguard h₀ hγ hγ₀ hh'

theorem vertical [FiniteDimensional ℝ E] (hE : SignSelect E)
    (f : ι → E × ℝ → ℝ) (k : ι → SignType)
    (hf : ∀ i, AnalyticAt ℝ (f i) (0,0)) (hr : ∀ i, RegularTest (f i))
    (hx : ∃ᶠ z in 𝓝 ((0:E),(0:ℝ)), (∀ i, sign (f i z) = k i) ∧ |z.2| < |L z.1|) :
    ∃ δ : ℝ → E × ℝ, AnalyticAt ℝ δ 0 ∧ δ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, sign (f i (δ t)) = k i := by
  obtain ⟨p,j,hp,he⟩ := monic_tests f k hf hr (hx.mono fun _ h => h.1)
  let P (i : Option ι) : E → ℝ[X] := i.elim (fun y => X^2-C ((L y)^2)) p
  let K (i : Option ι) := i.elim (-1:SignType) j
  have hh : ∀ i, MonicFamily (P i) := by
    rintro (_|i)
    · exact MonicFamily.guard L
    exact hp i
  have ht : ∃ᶠ z in 𝓝 ((0:E),(0:ℝ)), ∀ i, sign ((P i z.1).eval z.2) = K i := by
    apply (hx.and_eventually he).mono
    rintro z ⟨⟨hz,hl⟩,he'⟩ (_|i)
    · exact (guard_iff L z.1 z.2).mpr hl
    exact he'.mp hz i
  obtain ⟨δ,hδ,h₀,hd⟩ := polynomial (L := L) hE P K hh ⟨none,rfl,fun _ => rfl⟩ ht
  have hδ' : Tendsto δ (𝓝[>] 0) (𝓝 ((0:E),(0:ℝ))) := by
    rw [← show δ 0 = ((0:E),(0:ℝ)) from h₀]
    exact hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨δ,hδ,h₀,?_⟩
  filter_upwards [hd,hδ'.eventually he] with t ht he'
  exact he'.mpr fun i => ht (some i)

end UniqueCFT.Rigidity.Curve
end
