module

public import UniqueCFT.Conformal.Radial.MarkWardMap

/-! Finite covariance along the combined motion follows from the
two inversions of the common radial field, translation invariance
and homogeneity at level three. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Rigidity.Profile.Config ι}

def ReflectionLaw : Prop :=
  ∀ x : Rigidity.Profile.Config ι, ∀ u : ι → scalarLevel hμ hcf,
    x ∈ (Rigidity.Profile.separation ι).region →
    (∀ j, Rigidity.Profile.place x j ≠ 0) →
    primaryValue hμ hcf (reflected x) u =
      (∏ j, radius (Rigidity.Profile.place x j)^6) * primaryValue hμ hcf x u

variable (hI : ReflectionLaw hμ hcf (ι := ι))

include hI

theorem turn_law (Y : Velocity) (t : ℝ) (u : ι → scalarLevel hμ hcf)
    (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (hn : ∀ j, Rigidity.Profile.place x j ≠ 0)
    (hd : ∀ j, 0 < specialDenom (t • (-Y.b)) (Rigidity.Profile.place x j)) :
    turn Y t x ∈ (Rigidity.Profile.separation ι).region ∧
    primaryValue hμ hcf (turn Y t x) u =
      (∏ j, specialDenom (t • (-Y.b)) (Rigidity.Profile.place x j)^3) *
        primaryValue hμ hcf x u := by
  let y := translated (reflected x) (-(t • (-Y.b)))
  have hy : y ∈ (Rigidity.Profile.separation ι).region := by
    change 0 < (Rigidity.Profile.separation ι).val (translated _ _)
    rw [translated_separation]
    exact reflected_separated hx
  have he (j) : Rigidity.Profile.place y j = Kelvin.inv (Rigidity.Profile.place x j) -
      (t • (-Y.b)) := rfl
  have hn' (j) : Rigidity.Profile.place y j ≠ 0 :=
    (he j).symm ▸ turn_off (hn j) (hd j)
  rw [turn_reflected Y t hn]
  refine ⟨reflected_separated hy,?_⟩
  rw [hI y u hy hn',show primaryValue hμ hcf y u = _ from
      primaryValue_translate hμ hcf (reflected x) u (-(t • (-Y.b))),
    hI x u hx hn,←mul_assoc,←Finset.prod_mul_distrib]
  exact congrArg (· * primaryValue hμ hcf x u)
    (Finset.prod_congr rfl fun j _ => by rw [he]; exact turn_weight (hn j) _)

theorem moving_of_reflection : MovingLaw hμ hcf (ι := ι) := by
  intro x hx hn u Y
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, 0 < specialDenom (t • (-Y.b)) (Rigidity.Profile.place x j) := by
    apply eventually_all.mpr
    intro j
    have hp : 0 < specialDenom ((0:ℝ) • (-Y.b)) (Rigidity.Profile.place x j) := by
      rw [denom_zero]; exact zero_lt_one
    exact (hasDerivAt_specialDenom hp).continuousAt.eventually (lt_mem_nhds hp)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t*Y.a :=
    (path_scalar Y).continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hd,hs] with t ht hs'
  obtain ⟨hr,he⟩ := turn_law hμ hcf hI Y t u hx hn ht
  rw [path,primaryValue_scale hμ hcf _ _ hs' hr,he,←mul_assoc]
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem product_ward_of_reflection
    {K : Rigidity.Ward.Kernel ι (scalarLevel hμ hcf) ℝ}
    (he : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u, K x u = primaryValue hμ hcf x u)
    (hd : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u,
      DifferentiableAt ℝ (fun y => K y u) x) :
    Rigidity.Ward.WardLaw 0 K := by
  intro x hx Y
  exact (holds_iff (hd x hx)).mpr fun u =>
    moving_center hμ hcf he hx (moving_of_reflection hμ hcf hI) u (hd x hx u) Y

end UniqueCFT.Radial.Mark
end
