import Lake
open Lake DSL

package «renyi-cmc» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «RenyiCMC» where
  roots := #[`RenyiCMC]
