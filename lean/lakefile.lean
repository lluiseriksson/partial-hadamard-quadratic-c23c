import Lake
open Lake DSL

package PartialHadamardC23c where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib PartialHadamardC23c where
  roots := #[`PartialHadamardC23c]
