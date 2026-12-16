module

public import UniqueCFT.Lattice.Report.Arc.EdgeDensity
public import UniqueCFT.Lattice.Report.Arc.RapidPrimitive

/-! The two boundary terms of the exchanged insertion vanish by the
spatial estimates for centered even and inversion-odd densities. The
translation difference of the two represented densities is produced
by the one-letter bracket identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter
open scoped TensorProduct Topology

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]

structure SymmetricRows (R : Module.End B (Local B Y)) (ℓ : Local B Y →ₗ[B] B)
    (φ ψ : Y → Y) : Prop where
  spin : Function.Involutive φ
  inversion : Function.Involutive ψ
  commute : Function.Commute ψ φ
  unit_mean : ℓ (unit B Y) = 1
  shift_mean : ∀ i X, ℓ (shiftA B Y i X) = ℓ X
  inverse_mean : ∀ X, ℓ ((tableInvert ψ).baseChange B X) = ℓ X
  invariant : ∀ X, ℓ (R X) = ℓ X
  reverse_spin : ∀ X, (tableSpin φ).baseChange B (R X) = R ((tableSpin φ).baseChange B X)
  reverse_invert : ∀ X, (tableInvert ψ).baseChange B (R X) = R ((tableInvert ψ).baseChange B X)

structure ScalarDensity (ℓ : Local B Y →ₗ[B] B) (φ ψ : Y → Y) (V : Local B Y) : Prop where
  mean : ℓ V = 0
  even : (tableSpin φ).baseChange B V = V
  fixed : (tableInvert ψ).baseChange B V = V

def SpatialBound (n : ℕ) (L : Local B Y →ₗ[B] Mark B H) (J : Local B Y)
    (ℓ : Local B Y →ₗ[B] B) (φ ψ : Y → Y) : Prop :=
  ∀ (l : Mark B H →ₗ[ℝ] ℝ) (Z : Local B Y), ℓ Z = 0 →
    (tableSpin φ).baseChange B Z = Z → BandDecay n 1 (sample L l J Z) ∧
      ((tableInvert ψ).baseChange B Z = -Z → BandDecay n 2 (sample L l J Z))

variable {n : ℕ} {L : Local B Y →ₗ[B] Mark B H} {R : Module.End B (Local B Y)}
    {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y} {V I J : Local B Y}

theorem SymmetricRows.cell_limit (hs : SymmetricRows R ℓ φ ψ) (hn : 2 ≤ n) (ho : Odd n)
    (hv : ScalarDensity ℓ φ ψ V) (h : SpatialBound n L J ℓ φ ψ)
    (l : Mark B H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (∑ s ∈ Seam.cell n 0,
      (weigh (taper hn j 0) (pairAt L J (R (shiftA B Y s V))) -
        weigh (cellWeight (show 0 < n by omega) (taper hn (j+1) 0) s)
          (pairAt L J (R (shiftA B Y s V)))))) atTop (𝓝 0) := by
  apply Arc.cell_limit hn L l J ho R V
  intro s _
  have hm := site_mean hs.invariant hs.shift_mean hv.mean
  have he := site_spin hs.reverse_spin hv.even
  exact ⟨(h l _ (by rw [map_sub,hm,hm,sub_self]) (by rw [map_sub,he,he])).2
    (site_gap_invert hs.reverse_invert hv.fixed s), (h l _ (hm s) (he s)).1⟩

variable [FiniteDimensional ℝ B] [Fintype Y] {w : Radial.Weight} {a : Y} {q : B ⊗[ℝ] ↥(Radial.Space Y)}

omit [Fintype Y] in
theorem edge_limit_of_rapid (hn : 2 ≤ n) (ho : Odd n) (hs : SymmetricRows R ℓ φ ψ)
    (hv : ScalarDensity ℓ φ ψ V) (hi : ScalarDensity ℓ φ ψ I)
    (hW : RapidZero a (transported n R V I - V))
    (h : SpatialBound n L (R J) ℓ φ ψ) (l : Mark B H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (edgeTerms L R V I (taper hn j 0) (taper hn (j+1) 0)
      (show 0 < n by omega) J)) atTop (𝓝 0) := by
  obtain ⟨Z,U,hW,hp⟩ := hW.symmetric ℓ hs.unit_mean hs.shift_mean
    (transport_mean n hs.invariant hs.shift_mean hv.mean hi.mean) hs.spin hs.inversion
    hs.commute hs.inverse_mean (transport_spin n hs.reverse_spin hv.even hi.even)
    (transport_invert ho hs.reverse_invert hv.fixed hi.fixed)
  have hd := density_limit hn L l (R J) _ Z U hW
    (fun i => (h l _ (hp i).1 (hp i).2.2.1).2 (hp i).2.2.2.2)
    (fun i => (h l _ (hp i).2.1 (hp i).2.2.2.1).1)
  have ht := hd.neg.add (hs.cell_limit hn ho hv h l)
  rw [neg_zero,zero_add] at ht
  refine ht.congr fun j => ?_
  rw [edgeTerms,map_add]
  congr 1
  rw [weigh_map,weigh_map]
  unfold pairAt
  simp only [map_sub,weigh_sub,neg_sub]

theorem edge_limit (hn : 2 ≤ n) (ho : Odd n) (hs : SymmetricRows R ℓ φ ψ)
    (hv : ScalarDensity ℓ φ ψ V) (hi : ScalarDensity ℓ φ ψ I)
    (hV : Represents w a V q) (hT : Represents w a (transported n R V I) q)
    (h : SpatialBound n L (R J) ℓ φ ψ) (l : Mark B H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (edgeTerms L R V I (taper hn j 0) (taper hn (j+1) 0)
      (show 0 < n by omega) J)) atTop (𝓝 0) :=
  edge_limit_of_rapid hn ho hs hv hi (hT.ratio.sub hV.ratio) h l

end UniqueCFT.Report.Arc
end
