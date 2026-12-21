import Erdos1020General.CodeRows01

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr1818 : Term Entry := (.mul (.mul .one .one) (.atom entry1179))
def expr1820 : Term Entry := (.div (.add expr1818 expr1818) (.nat 2))
def expr1821 : Term Entry := (.mul (.mul .one .one) (.atom entry1290))
def expr1823 : Term Entry := (.div (.add expr1821 expr1821) (.nat 2))
def expr1824 : Term Entry := (.mul (.mul .one .one) (.atom entry1167))
def expr1826 : Term Entry := (.div (.add expr1824 expr1824) (.nat 2))
def expr1828 : Term Entry := (.mul (.mul .one .one) (.atom entry1160))
def expr1830 : Term Entry := (.div (.add expr1828 expr1828) (.nat 2))
def baseBlocks208 : List (Term Entry) := [
  expr1747, expr1750,
  expr1753, expr1756,
  expr1760, expr1766,
  expr1769, expr1772,
  expr1776, expr1780,
  expr1786, expr1792,
  expr1796, expr1799,
  expr1802, expr1805,
  expr1808, expr1811,
  expr1814, expr1817,
  expr1820, expr1823,
  expr1826, expr1830]
def expr1832 : Term Entry := (.mul (.mul .one .one) (.atom entry1157))
def expr1834 : Term Entry := (.div (.add expr1832 expr1832) (.nat 2))
def expr1836 : Term Entry := (.mul (.mul .one .one) (.atom entry1155))
def expr1838 : Term Entry := (.div (.add expr1836 expr1836) (.nat 2))
def expr1840 : Term Entry := (.mul (.mul .one .one) (.atom entry1158))
def expr1842 : Term Entry := (.div (.add expr1840 expr1840) (.nat 2))
def expr1844 : Term Entry := (.mul (.mul .one .one) (.atom entry1164))
def expr1846 : Term Entry := (.div (.add expr1844 expr1844) (.nat 2))
def expr1848 : Term Entry := (.mul (.mul .one .one) (.atom entry1165))
def expr1850 : Term Entry := (.div (.add expr1848 expr1848) (.nat 2))
def expr1856 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1288)) (.mul (.mul .one .one) (.atom entry1289))) (.nat 2))
def expr1858 : Term Entry := (.mul (.mul .one .one) (.atom entry1287))
def expr1860 : Term Entry := (.div (.add expr1858 expr1858) (.nat 2))
def expr1862 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1286))
def expr1864 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1286))
def expr1867 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1239))
def expr1868 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1239))
def expr1870 : Term Entry := (.div (.add expr1867 expr1868) (.nat 2))
def expr1871 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1213))
def expr1872 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1213))
def expr1874 : Term Entry := (.div (.add expr1871 expr1872) (.nat 2))
def expr1878 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry416)) (.atom entry1198))) (.nat 2))
def expr1879 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1225))
def expr1880 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1225))
def expr1883 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1261))
def expr1884 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1261))
def expr1886 : Term Entry := (.div (.add expr1883 expr1884) (.nat 2))
def expr1894 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry416)) (.atom entry1181))) (.nat 2))
def expr1895 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1167))
def expr1896 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1167))
def expr1899 : Term Entry := (.mul (.atom entry416) (.atom entry416))
def expr1900 : Term Entry := (.mul expr1899 (.atom entry1286))
def expr1904 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1286))
def expr1906 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1286))
def expr1909 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1239))
def expr1910 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1239))
def expr1912 : Term Entry := (.div (.add expr1909 expr1910) (.nat 2))
def expr1913 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1213))
def expr1914 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1213))
def expr1916 : Term Entry := (.div (.add expr1913 expr1914) (.nat 2))
def expr1920 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1358)) (.atom entry1198))) (.nat 2))
def expr1921 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1225))
def expr1922 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1225))
def expr1925 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1261))
def expr1926 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1261))
def expr1928 : Term Entry := (.div (.add expr1925 expr1926) (.nat 2))
def baseBlocks232 : List (Term Entry) := [
  expr1834, expr1838,
  expr1842, expr1846,
  expr1850, expr1856,
  expr1860, (.div (.add expr1862 expr1864) (.nat 2)),
  expr1870, expr1874,
  expr1878, (.div (.add expr1879 expr1880) (.nat 2)),
  expr1886, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry416)) (.atom entry1273))) (.nat 2)),
  expr1894, (.div (.add expr1895 expr1896) (.nat 2)),
  (.div (.add expr1900 expr1900) (.nat 2)), (.div (.add expr1904 expr1906) (.nat 2)),
  expr1912, expr1916,
  expr1920, (.div (.add expr1921 expr1922) (.nat 2)),
  expr1928, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1358)) (.atom entry1273))) (.nat 2))]
def expr1936 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1358)) (.atom entry1181))) (.nat 2))
def expr1937 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1167))
def expr1938 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1167))
def expr1941 : Term Entry := (.mul (.atom entry1358) (.atom entry416))
def expr1942 : Term Entry := (.mul expr1941 (.atom entry1286))
def expr1943 : Term Entry := (.mul (.atom entry416) (.atom entry1358))
def expr1944 : Term Entry := (.mul expr1943 (.atom entry1286))
def expr1947 : Term Entry := (.mul (.atom entry1358) (.atom entry1358))
def expr1948 : Term Entry := (.mul expr1947 (.atom entry1286))
def expr1951 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1193))
def expr1952 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1193))
def expr1954 : Term Entry := (.div (.add expr1951 expr1952) (.nat 2))
def expr1955 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1210))
def expr1969 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1174)) (.mul (.mul .one (.atom entry416)) (.atom entry1174))) (.nat 2))
def expr1970 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1160))
def expr1971 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1160))
def expr1974 : Term Entry := (.mul expr1899 (.atom entry1239))
def expr1977 : Term Entry := (.mul expr1943 (.atom entry1239))
def expr1978 : Term Entry := (.mul expr1941 (.atom entry1239))
def expr1981 : Term Entry := (.mul expr1899 (.atom entry1213))
def expr1983 : Term Entry := (.div (.add expr1981 expr1981) (.nat 2))
def expr1984 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1193))
def expr1985 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1193))
def expr1987 : Term Entry := (.div (.add expr1984 expr1985) (.nat 2))
def expr1988 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1210))
def expr2002 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1174)) (.mul (.mul .one (.atom entry1358)) (.atom entry1174))) (.nat 2))
def baseBlocks256 : List (Term Entry) := [
  expr1936, (.div (.add expr1937 expr1938) (.nat 2)),
  (.div (.add expr1942 expr1944) (.nat 2)), (.div (.add expr1948 expr1948) (.nat 2)),
  expr1870, expr1874,
  expr1878, expr1954,
  (.div (.add expr1955 (.mul (.mul .one (.atom entry416)) (.atom entry1220))) (.nat 2)), (.div (.add expr1879 (.mul (.mul .one (.atom entry416)) (.atom entry1246))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1237)) (.mul (.mul .one (.atom entry416)) (.atom entry1268))) (.nat 2)), expr1969,
  (.div (.add expr1970 expr1971) (.nat 2)), (.div (.add expr1974 expr1974) (.nat 2)),
  (.div (.add expr1977 expr1978) (.nat 2)), expr1983,
  expr1912, expr1916,
  expr1920, expr1987,
  (.div (.add expr1988 (.mul (.mul .one (.atom entry1358)) (.atom entry1220))) (.nat 2)), (.div (.add expr1921 (.mul (.mul .one (.atom entry1358)) (.atom entry1246))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1237)) (.mul (.mul .one (.atom entry1358)) (.atom entry1268))) (.nat 2)), expr2002]
def expr2003 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1160))
def expr2004 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1160))
def expr2009 : Term Entry := (.mul expr1947 (.atom entry1239))
def expr2012 : Term Entry := (.mul expr1941 (.atom entry1213))
def expr2013 : Term Entry := (.mul expr1943 (.atom entry1213))
def expr2015 : Term Entry := (.div (.add expr2012 expr2013) (.nat 2))
def expr2016 : Term Entry := (.mul expr1947 (.atom entry1213))
def expr2018 : Term Entry := (.div (.add expr2016 expr2016) (.nat 2))
def expr2045 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1178)) (.mul (.mul .one (.atom entry416)) (.atom entry1178))) (.nat 2))
def expr2046 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1164))
def expr2047 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1164))
def expr2050 : Term Entry := (.mul expr1899 (.atom entry1261))
def expr2053 : Term Entry := (.mul expr1943 (.atom entry1261))
def expr2054 : Term Entry := (.mul expr1941 (.atom entry1261))
def expr2065 : Term Entry := (.mul expr1899 (.atom entry1258))
def baseBlocks280 : List (Term Entry) := [
  (.div (.add expr2003 expr2004) (.nat 2)), (.div (.add expr1978 expr1977) (.nat 2)),
  (.div (.add expr2009 expr2009) (.nat 2)), expr2015,
  expr2018, expr1886,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1246)) expr1880) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1243)) (.mul (.mul .one (.atom entry416)) (.atom entry1210))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1241)) (.mul (.mul .one (.atom entry416)) (.atom entry1195))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1244)) (.mul (.mul .one (.atom entry416)) (.atom entry1222))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1258)) (.mul (.mul .one (.atom entry416)) (.atom entry1258))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1259)) (.mul (.mul .one (.atom entry416)) (.atom entry1270))) (.nat 2)),
  expr2045, (.div (.add expr2046 expr2047) (.nat 2)),
  (.div (.add expr2050 expr2050) (.nat 2)), (.div (.add expr2053 expr2054) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry1246)) (.mul expr1899 (.atom entry1225))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1246)) (.mul expr1941 (.atom entry1225))) (.nat 2)),
  (.div (.add expr2065 expr2065) (.nat 2)), expr1928,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1246)) expr1922) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1243)) (.mul (.mul .one (.atom entry1358)) (.atom entry1210))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1241)) (.mul (.mul .one (.atom entry1358)) (.atom entry1195))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1244)) (.mul (.mul .one (.atom entry1358)) (.atom entry1222))) (.nat 2))]
def expr2094 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1178)) (.mul (.mul .one (.atom entry1358)) (.atom entry1178))) (.nat 2))
def expr2095 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1164))
def expr2096 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1164))
def expr2101 : Term Entry := (.mul expr1947 (.atom entry1261))
def expr2116 : Term Entry := (.mul expr1947 (.atom entry1258))
def expr2119 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1188))
def expr2120 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1188))
def expr2137 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1171)) (.mul (.mul .one (.atom entry416)) (.atom entry1171))) (.nat 2))
def expr2138 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1157))
def expr2139 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1157))
def expr2144 : Term Entry := (.mul expr1899 (.atom entry1198))
def expr2147 : Term Entry := (.mul expr1943 (.atom entry1198))
def expr2148 : Term Entry := (.mul expr1941 (.atom entry1198))
def baseBlocks304 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1258)) (.mul (.mul .one (.atom entry1358)) (.atom entry1258))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1259)) (.mul (.mul .one (.atom entry1358)) (.atom entry1270))) (.nat 2)),
  expr2094, (.div (.add expr2095 expr2096) (.nat 2)),
  (.div (.add expr2054 expr2053) (.nat 2)), (.div (.add expr2101 expr2101) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1246)) (.mul expr1943 (.atom entry1225))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry1246)) (.mul expr1947 (.atom entry1225))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1258)) (.mul expr1943 (.atom entry1258))) (.nat 2)), (.div (.add expr2116 expr2116) (.nat 2)),
  expr1874, expr1878,
  expr1954, (.div (.add expr2119 expr2120) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1195)) (.mul (.mul .one (.atom entry416)) (.atom entry1217))) (.nat 2)), (.div (.add expr1955 (.mul (.mul .one (.atom entry416)) (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1211)) (.mul (.mul .one (.atom entry416)) (.atom entry1265))) (.nat 2)), expr2137,
  (.div (.add expr2138 expr2139) (.nat 2)), expr1983,
  (.div (.add expr2013 expr2012) (.nat 2)), (.div (.add expr2144 expr2144) (.nat 2)),
  (.div (.add expr2147 expr2148) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry1210)) (.mul expr1899 (.atom entry1243))) (.nat 2))]
def expr2159 : Term Entry := (.mul expr1899 (.atom entry1193))
def expr2162 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1188))
def expr2163 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1188))
def expr2180 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1171)) (.mul (.mul .one (.atom entry1358)) (.atom entry1171))) (.nat 2))
def expr2181 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1157))
def expr2182 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1157))
def expr2187 : Term Entry := (.mul expr1947 (.atom entry1198))
def expr2202 : Term Entry := (.mul expr1947 (.atom entry1193))
def expr2206 : Term Entry := (.mul (.mul .one .one) (.atom entry1183))
def expr2208 : Term Entry := (.div (.add expr2206 expr2206) (.nat 2))
def expr2210 : Term Entry := (.mul (.mul .one .one) (.atom entry1186))
def expr2212 : Term Entry := (.mul (.mul .one .one) (.atom entry1214))
def baseBlocks328 : List (Term Entry) := [
  (.div (.add (.mul expr1943 (.atom entry1210)) (.mul expr1941 (.atom entry1243))) (.nat 2)), (.div (.add expr2159 expr2159) (.nat 2)),
  expr1916, expr1920,
  expr1987, (.div (.add expr2162 expr2163) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1195)) (.mul (.mul .one (.atom entry1358)) (.atom entry1217))) (.nat 2)), (.div (.add expr1988 (.mul (.mul .one (.atom entry1358)) (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1211)) (.mul (.mul .one (.atom entry1358)) (.atom entry1265))) (.nat 2)), expr2180,
  (.div (.add expr2181 expr2182) (.nat 2)), expr2015,
  expr2018, (.div (.add expr2148 expr2147) (.nat 2)),
  (.div (.add expr2187 expr2187) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1210)) (.mul expr1943 (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry1210)) (.mul expr1947 (.atom entry1243))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1193)) (.mul expr1943 (.atom entry1193))) (.nat 2)),
  (.div (.add expr2202 expr2202) (.nat 2)), expr1715,
  expr1719, expr1723,
  expr2208, (.div (.add expr2210 expr2212) (.nat 2))]
def expr2216 : Term Entry := (.mul (.mul .one .one) (.atom entry1240))
def expr2220 : Term Entry := (.mul (.mul .one .one) (.atom entry1191))
def expr2222 : Term Entry := (.mul (.mul .one .one) (.atom entry1262))
def expr2226 : Term Entry := (.mul (.mul .one .one) (.atom entry1168))
def expr2228 : Term Entry := (.div (.add expr2226 expr2226) (.nat 2))
def expr2230 : Term Entry := (.mul (.mul .one .one) (.atom entry1154))
def expr2232 : Term Entry := (.div (.add expr2230 expr2230) (.nat 2))
def expr2258 : Term Entry := (.mul (.mul .one .one) (.atom entry1182))
def expr2260 : Term Entry := (.div (.add expr2258 expr2258) (.nat 2))
def expr2299 : Term Entry := (.mul (.atom entry1341) (.atom entry416))
def expr2301 : Term Entry := (.mul (.atom entry416) (.atom entry1341))
def expr2305 : Term Entry := (.mul (.atom entry1341) (.atom entry1358))
def expr2307 : Term Entry := (.mul (.atom entry1358) (.atom entry1341))
def baseBlocks352 : List (Term Entry) := [
  (.div (.add expr1741 expr2216) (.nat 2)), (.div (.add expr2220 expr2222) (.nat 2)),
  expr2228, expr2232,
  (.div (.add expr1952 expr1951) (.nat 2)), (.div (.add expr1985 expr1984) (.nat 2)),
  (.div (.add expr2120 expr2119) (.nat 2)), (.div (.add expr2163 expr2162) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1190)) (.mul (.mul (.atom entry416) .one) (.atom entry1240))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1190)) (.mul (.mul (.atom entry1358) .one) (.atom entry1240))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1185)) (.mul (.mul (.atom entry416) .one) (.atom entry1185))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1185)) (.mul (.mul (.atom entry1358) .one) (.atom entry1185))) (.nat 2)),
  expr2260, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1286)) (.mul (.mul .one (.atom entry1341)) (.atom entry1286))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1239)) (.mul (.mul .one (.atom entry1341)) (.atom entry1239))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1213)) (.mul (.mul .one (.atom entry1341)) (.atom entry1213))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1341)) (.atom entry1198))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1225)) (.mul (.mul .one (.atom entry1341)) (.atom entry1225))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1261)) (.mul (.mul .one (.atom entry1341)) (.atom entry1261))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1341)) (.atom entry1273))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1341)) (.atom entry1181))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1167)) (.mul (.mul .one (.atom entry1341)) (.atom entry1167))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1286)) (.mul expr2301 (.atom entry1286))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1286)) (.mul expr2307 (.atom entry1286))) (.nat 2))]

#print axioms baseBlocks352
end Erdos1020.Slice.Traces.Moments.Code
