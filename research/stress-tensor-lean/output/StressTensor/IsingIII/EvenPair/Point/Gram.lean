module

public import StressTensor.IsingIII.EvenPair.Point.Kernel
import Mathlib.Tactic.FinCases

/-! # Vacuum and Gram limits of two independent plane windows -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

variable {ι : Type*} {l : Filter ι}
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments (Probe.law μ p) K)
    {s t : ℝ} {X Y W Z : Plane.Place}

def positions (t : ℝ) (X Y W Z : Plane.Place) : Config 2 4 :=
  ![Plane.join 0 X, Plane.join 0 Y, Plane.join t W, Plane.join t Z]

theorem positions_injective (ht : 0 < t) (hxy : X ≠ Y) (hwz : W ≠ Z) :
    Function.Injective (positions t X Y W Z) := by
  intro i j h
  have ha := congrFun h 0
  have hb := congrArg Plane.foot h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | simp [positions, ht.ne, ht.ne', hxy, hxy.symm, hwz, hwz.symm] at ha hb

include hK

theorem tendsto_vacuum_window (ht : 0 ≤ t) (hxy : X ≠ Y)
    {x y : ι → Plane.Place} {i j : ι → ℕ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hi : Tendsto i l atTop) (hj : Tendsto j l atTop) :
    Tendsto (fun a => ⟪GNS.vacuum R,
      (timeHeat R).T t (pair M hμ F (window (x a) (i a)) (window (y a) (j a)))⟫_ℂ)
      l (𝓝 (K 2 ![Plane.join 0 X, Plane.join 0 Y] : ℂ)) := by
  have he : (fun r : Fin 2 => Plane.join 0 (![X,Y] r)) =
      ![Plane.join 0 X, Plane.join 0 Y] := by
    funext r
    fin_cases r <;> rfl
  have hin : Function.Injective (fun r : Fin 2 => Plane.join 0 (![X,Y] r)) := by
    intro r q h
    have h' := congrArg Plane.foot h
    fin_cases r <;> fin_cases q <;> first | rfl | simp [hxy, hxy.symm] at h'
  have h := tendsto_reading_prod hμ F hK (fun _ => 0) ![X,Y] hin
    (l := l) (x := ![x,y]) (k := ![i,j])
    (by intro r; fin_cases r <;> first | exact hx | exact hy)
    (by intro r; fin_cases r <;> first | exact hi | exact hj)
  rw [he] at h
  refine h.ofReal.congr fun a => ?_
  rw [vacuum_heat_pair M hμ F ht]
  exact congrArg Complex.ofReal (integral_congr_ae
    (Eventually.of_forall fun ω => Fin.prod_univ_two _))

theorem tendsto_inner_window (hs : 0 < s) (ht : 0 < t) (hxy : X ≠ Y) (hwz : W ≠ Z)
    {x y w z : ι → Plane.Place} {i j k m : ι → ℕ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (hw : Tendsto w l (𝓝 W)) (hz : Tendsto z l (𝓝 Z))
    (hi : Tendsto i l atTop) (hj : Tendsto j l atTop)
    (hk : Tendsto k l atTop) (hm : Tendsto m l atTop) :
    Tendsto (fun a =>
      ⟪(timeHeat R).T s (pair M hμ F (window (x a) (i a)) (window (y a) (j a))),
       (timeHeat R).T t (pair M hμ F (window (w a) (k a)) (window (z a) (m a)))⟫_ℂ)
      l (𝓝 (K 4 (positions (s+t) X Y W Z) : ℂ)) := by
  have he : (fun r : Fin 4 => Plane.join (![0,0,s+t,s+t] r) (![X,Y,W,Z] r)) =
      positions (s+t) X Y W Z := by
    funext r
    fin_cases r <;> rfl
  have h := tendsto_reading_prod hμ F hK ![0,0,s+t,s+t] ![X,Y,W,Z]
    (by rw [he]; exact positions_injective (add_pos hs ht) hxy hwz)
    (l := l) (x := ![x,y,w,z]) (k := ![i,j,k,m])
    (by intro r; fin_cases r <;> first | exact hx | exact hy | exact hw | exact hz)
    (by intro r; fin_cases r <;> first | exact hi | exact hj | exact hk | exact hm)
  rw [he] at h
  refine h.ofReal.congr fun a => ?_
  rw [inner_heat_pair M hμ F hs.le ht.le]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  exact Eq.trans (Fin.prod_univ_four _) (mul_assoc _ _ _)

end StressTensor.IsingIII.EvenPair.Point
end
