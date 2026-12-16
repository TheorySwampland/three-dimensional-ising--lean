module

public import UniqueCFT.Lattice.Report.Arc.MarkedBalance
public import UniqueCFT.Lattice.Report.Arc.Far.Invisible

/-! The posterior, the transported density and the marked input share
the same two nested cutoffs. The invisible summand is removed before the
annular test. A resampling identity erases the report derivative itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter TensorProduct
open scoped Topology TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading b n Y} {D : Differential A B} {V : Local B Y}
    {H : Type} [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    {M : Mark A H →ₗ[A] Local A Y} {C : Module.End A (Mark A H)}
    {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}

set_option maxHeartbeats 1000000 in
theorem marked_exchange (hn : 2 ≤ n) (h : Solved w a q T)
    (c : Base B) (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L) :
    let r := D.project.toLinearMap.rTensor _ q
    let R := reverse w a r (T.project c D.project)
    let I := D.insertion c T R 0 (unit B Y)
    let N := Resampling.extended c w a r
    WordLaw w a r r (T.project c D.project) →
    (∀ F ∈ N, L F = 0) →
    (∀ J, L (R J) = D.lowerMap C (L J)) →
    (∀ x, R (D.lowerMap M x) - D.lowerMap M (D.lowerMap C x) ∈ N) →
    SymmetricRows R ℓ φ ψ → ScalarDensity ℓ φ ψ V → ScalarDensity ℓ φ ψ I →
    RapidZero a (transported n R V I - V) →
    (∀ x, SpatialBound n L (D.lowerMap M x) ℓ φ ψ) →
    ∀ (x : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ),
      Tendsto (fun j => l ((connection D L ((reverse w a q T).comp M) V (taper hn j 0) -
        D.lowerMap C * connection D L M V (taper hn (j+1) 0)) x)) atTop (𝓝 0) := by
  intro r R I N hw hz hl hm hs hv hi hT hx
  have h₀ := h.project c D.project
  have hr₀ := regularEnergy_push hr D.project.toLinearMap
  let U := D.insertion c T R
  have hproj (m : ℕ) (F : Local B Y) : L (Resampling.project c w a r m F) = L F := by
    simpa only [Arc.shift_zero] using (Far.replace_shift hr₀ hz m 0 F).symm
  have hu : ∀ z J, L (U z J) = 0 := Differential.read_insertion h₀ hw L hproj
  have hR : D.lowerMap (reverse w a q T) = R := h.lower_reverse c D
  let e := fun j => connection D L ((reverse w a q T).comp M) V (taper hn j 0) -
        D.lowerMap C * connection D L M V (taper hn (j+1) 0)
  apply slot_test e
  intro v l
  let x : Mark B H := 1 ⊗ₜ[ℝ] v
  have hJ := (hx (D.lowerMap C x)).congr hn hL hz hr₀ (hm x)
  have he := edge_limit_of_rapid hn ho hs hv hi hT hJ l
  have hb := marked_balance hn h c hr ho hV hL (M (1 ⊗ₜ[ℝ] v)) l
  have ht := hb.add he
  rw [add_zero] at ht
  refine ht.congr fun j => ?_
  change _ = l (e j x)
  unfold e
  rw [exchange_identity L R U V I _ _ (show 0 < n by omega) D (reverse w a q T) M C hR hl hu x,
    map_add]
  have hu' : D.lowerMap M x = D.project.toLinearMap.rTensor _ (M (1 ⊗ₜ[ℝ] v)) := by
    unfold x
    rw [D.lowerMap_tmul,one_smul]
  simp only [hu']
  rfl

end UniqueCFT.Report.Arc.Posterior
end
