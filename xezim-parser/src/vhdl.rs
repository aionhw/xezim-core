//! Shared VHDL input classification for the two command line tools.

/// The VHDL revision a design is analysed as (`--std=08`, `--std=19`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VhdlStd {
    #[default]
    V2008,
    V2019,
}

impl VhdlStd {
    /// The revision named by a `--std=` value (`08`, `2008`, `19`, `2019`).
    pub fn from_arg(v: &str) -> Option<VhdlStd> {
        match v {
            "08" | "2008" => Some(VhdlStd::V2008),
            "19" | "2019" => Some(VhdlStd::V2019),
            _ => None,
        }
    }
}

/// Whether `path` names a VHDL source (`.vhd`, `.vhdl`).
pub fn is_vhdl_path(path: &str) -> bool {
    path.rsplit_once('.')
        .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("vhd") || ext.eq_ignore_ascii_case("vhdl"))
}
