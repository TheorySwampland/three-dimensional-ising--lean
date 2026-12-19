module

public import StressTensor.IsingIII.EvenPair.Window.Estimate
public import StressTensor.IsingIII.EvenPair.Point.Main

/-! Recovering separated window products from heated point pairs.
Compact supports allow both shrinking indices to be uniform. Positive
heat is removed only after the exact identity for the windows is known. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Window

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace
open StressTensor.IsingIII.EvenPair.Point (window single pair pair_first pair_second)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

#check @Point.tendsto_window
#check @IsCompact.mem_prod_nhdsSet_of_forall
#check @Filter.Eventually.self_of_nhdsSet
#check @Filter.Eventually.curry
#check @ge_of_tendsto
#check @ContinuousLinearMap.adjoint_inner_left
#check @Point.pair_eq

variable {u v : Plane.trials} {d : ℝ}

theorem distinct_of_separated (hs : Separated u v)
    {X Y : Plane.Place} (hX : X ∈ tsupport u.val) (hY : Y ∈ tsupport v.val) : X ≠ Y := by
  obtain ⟨z,w,r,s,_,_,h,hu,hv⟩ := hs
  rintro rfl
  have hx := Metric.mem_ball.mp (hu ⟨X,hX,rfl⟩)
  have hy := Metric.mem_ball.mp (hv ⟨X,hY,rfl⟩)
  rw [dist_comm] at hx
  exact (h.trans_le (dist_triangle z (Plane.planar X) w)).not_ge (add_lt_add hx hy).le

theorem uniform_small (hd : 0 < d) (hs : Separated u v) (z : GNS.space R)
    (hz : ∀ X Y, X ≠ Y → ⟪z, Point.point M hμ F d X Y⟫_ℂ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ × ℕ in atTop, ∀ X ∈ tsupport u.val, ∀ Y ∈ tsupport v.val,
      ‖⟪z, (timeHeat R).T d (pair M hμ F (window X k.1) (window Y k.2))⟫_ℂ‖ ≤ ε := by
  let K := tsupport u.val ×ˢ tsupport v.val
  have hK : IsCompact K := u.property.2.isCompact.prod v.property.2.isCompact
  have hp : ∀ᶠ a in (atTop : Filter (ℕ × ℕ)) ×ˢ 𝓝ˢ K,
      ‖⟪z, (timeHeat R).T d
        (pair M hμ F (window a.2.1 a.1.1) (window a.2.2 a.1.2))⟫_ℂ‖ ≤ ε := by
    refine hK.mem_prod_nhdsSet_of_forall ?_
    intro q hq
    have hn := distinct_of_separated hs hq.1 hq.2
    let l := (atTop : Filter (ℕ × ℕ)) ×ˢ 𝓝 q
    have hi : Tendsto Prod.fst l ((atTop : Filter ℕ) ×ˢ atTop) := by
      rw [prod_atTop_atTop_eq]
      exact tendsto_fst
    have ht := Point.tendsto_window M hμ F hd hn (l := l)
      ((continuous_fst.tendsto q).comp tendsto_snd)
      ((continuous_snd.tendsto q).comp tendsto_snd) (tendsto_fst.comp hi) (tendsto_snd.comp hi)
    have he := ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) ht).norm
    rw [hz _ _ hn, norm_zero] at he
    exact he.eventually_le_const hε
  exact hp.curry.mono fun _ h X hx Y hy => h.self_of_nhdsSet (X,Y) ⟨hx,hy⟩

/-- Any test vector annihilating all heated pairs of distinct points
also annihilates every heated product of separated compact windows. -/
theorem annihilate_pair (hd : 0 < d) (hs : Separated u v) (z : GNS.space R)
    (hz : ∀ X Y, X ≠ Y → ⟪z, Point.point M hμ F d X Y⟫_ℂ = 0) :
    ⟪z, (timeHeat R).T d (pair M hμ F u v)⟫_ℂ = 0 := by
  have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (h₀.const_mul (∫ X, ‖u.val X‖)).const_mul (∫ Y, ‖v.val Y‖)
  rw [mul_zero, mul_zero] at hl
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact pair_estimate M hμ F hd z u v (uniform_small M hμ F hd hs z hz hε)

/-- No self-adjointness or commutation with the heat semigroup is needed. -/
theorem fixesSeparated (P : GNS.space R →L[ℂ] GNS.space R)
    (hfix : ∀ X Y, X ≠ Y → ∀ d : ℝ, 0 < d →
      P (Point.point M hμ F d X Y) = Point.point M hμ F d X Y) :
    FixesSeparated M hμ F P := by
  intro u v hs x y hx hy
  rw [← Point.pair_eq M hμ F hx hy]
  have ht := timeHeat_tendsto R (pair M hμ F u v)
  refine tendsto_nhds_unique_of_eventuallyEq ((P.continuous.tendsto _).comp ht) ht ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  apply ext_inner_left ℂ
  intro z
  have hz := annihilate_pair M hμ F hd hs (P.adjoint z - z) (fun X Y hne => by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hfix X Y hne d hd, sub_self])
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, sub_eq_zero] at hz
  exact hz

#check @distinct_of_separated
#print axioms distinct_of_separated
#check @uniform_small
#print axioms uniform_small
#check @annihilate_pair
#print axioms annihilate_pair
#check @fixesSeparated
#print axioms fixesSeparated

end StressTensor.IsingIII.EvenPair.Window
end
