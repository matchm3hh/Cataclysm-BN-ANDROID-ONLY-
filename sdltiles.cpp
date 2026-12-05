#if defined(TILES)

#    include "sdltiles.h" // IWYU pragma: associated

#    include <cstdlib>
#    include <fstream>
#    include <string>
#    include <vector>

#    include "avatar.h"
#    include "cata_tiles.h"
#    include "cata_utility.h"
#    include "catacharset.h"
#    include "color.h"
#    include "color_loader.h"
#    include "cuboid_rectangle.h"
#    include "cursesdef.h" // IWYU pragma: associated
#    include "cursesport.h"
#    include "debug.h"
#    include "dynamic_atlas.h"
#    include "filesystem.h"
#    include "font_loader.h"
#    include "game.h"
#    include "game_ui.h"
#    include "get_version.h"
#    include "hash_utils.h"
#    include "input.h"
#    include "json.h"
#    include "make_static.h"
#    include "map/mapbuffer.h"
#    include "mission.h"
#    include "mongroup.h"
#    include "npc.h"
#    include "options.h"
#    include "output.h"
#    include "overmap/note_label_utils.h"
#    include "overmap/overmap_label.h"
#    include "overmap/overmap_label_note.h"
#    include "overmap/overmap_location.h"
#    include "overmap/overmap_special.h"
#    include "overmap/overmap_ui.h"
#    include "overmap/overmapbuffer.h"
#    include "path_info.h"
#    include "point.h"
#    include "profile.h"
#    include "regional_settings.h"
#    include "rng.h"
#    include "runtime_handlers.h"
#    include "sdl/window_texture_cache.h"
#    include "sdl_font.h"
#    include "sdl_geometry.h"
#    include "sdl_utils.h"
#    include "sdl_wrappers.h"
#    include "sdlsound.h"
#    include "string_formatter.h"
#    include "ui_manager.h"
#    include "uistate.h"
#    include "wcwidth.h"
#    include "worldfactory.h"

#    include <algorithm>
#    include <array>
#    include <cassert>
#    include <climits>
#    include <cmath>
#    include <cstdint>
#    include <cstring>
#    include <exception>
#    include <fstream>
#    include <iterator>
#    include <limits>
#    include <map>
#    include <memory>
#    include <optional>
#    include <ranges>
#    include <set>
#    include <stack>
#    include <stdexcept>
#    include <type_traits>
#    include <unordered_map>
#    include <vector>

#if defined(__linux__)
#   include <cstdlib> // getenv()/setenv()
#endif

#if defined(_WIN32)
#   if 1 // HACK: Hack to prevent reordering of #include "platform_win.h" by IWYU
#       include "platform_win.h"
#   endif
#   include <shlwapi.h>
#endif

#if defined(__ANDROID__)
#include <jni.h>

#include "action.h"
#include "inventory.h"
#include "map/map.h"
#include "vehicle/vehicle.h"
#include "vehicle/vehicle_part.h"
#include "vehicle/vpart_position.h"
#include "worldfactory.h"
#endif

#define dbg(x) DebugLogFL((x),DC::SDL)

//***********************************
//Globals                           *
//***********************************

std::shared_ptr<cata_tiles> tilecontext;
std::shared_ptr<cata_tiles> overmap_tilecontext;
static Uint64 lastupdate = 0;
static uint32_t interval = 25;
static bool needupdate = false;
static bool clear_display_buffer_before_redraw = false;
static const std::string empty_string;

palette_array windowsPalette;

static Font_Ptr font;
static Font_Ptr map_font;
static Font_Ptr overmap_font;

static SDL_Window_Ptr window;
static SDL_Renderer_Ptr renderer;
static SDL_PixelFormat format = SDL_PIXELFORMAT_UNKNOWN;
static SDL_Texture_Ptr display_buffer;
static GeometryRenderer_Ptr geometry;
#if defined(__ANDROID__)
static SDL_Texture_Ptr touch_joystick;
static SDL_Texture_Ptr hud_icons; // icon sheet for the upper-left action menu (optional)
static bool hud_icons_tried = false;
#endif
static int WindowWidth;        //Width of the actual window, not the curses window
static int WindowHeight;       //Height of the actual window, not the curses window
// input from various input sources. Each input source sets the type and
// the actual input value (key pressed, mouse button clicked, ...)
// This value is finally returned by input_manager::get_input_event.
static input_event last_input;

static constexpr int ERR = -1;
static int inputdelay;         //How long getch will wait for a character to be typed
static Uint64 delaydpad =
    std::numeric_limits<Uint64>::max();     // Used for entering diagonal directions with d-pad.
static Uint64 dpad_delay =
    100;   // Delay in milliseconds between registering a d-pad event and processing it.
static bool dpad_continuous = false;  // Whether we're currently moving continuously with the dpad.
static int lastdpad = ERR;      // Keeps track of the last dpad press.
static int queued_dpad = ERR;   // Queued dpad press, for individual button presses.
int fontwidth;          //the width of the font, background is always this size
int fontheight;         //the height of the font, background is always this size
static int TERMINAL_WIDTH;
static int TERMINAL_HEIGHT;
bool fullscreen;
int scaling_factor;

static SDL_Joystick *joystick; // Only one joystick for now.

using cata_cursesport::curseline;
using cata_cursesport::cursecell;
static std::vector<curseline> oversized_framebuffer;
static std::vector<curseline> terminal_framebuffer;
static std::weak_ptr<void> winBuffer; //tracking last drawn window to fix the framebuffer
static int fontScaleBuffer; //tracking zoom levels to fix framebuffer w/tiles

namespace
{
// pixels of windows marked by cache_window_pixels()
window_texture_cache window_pixels;
} // namespace

//***********************************
//Non-curses, Window functions      *
//***********************************

static bool operator==( const cata_cursesport::WINDOW *const lhs, const catacurses::window &rhs )
{
    return lhs == rhs.get();
}

static void ClearScreen()
{
    SetRenderDrawColor( renderer, 0, 0, 0, 255 );
    RenderClear( renderer );
}

static void InitSDL()
{
    SDL_InitFlags init_flags = SDL_INIT_VIDEO | SDL_INIT_AUDIO;

    throwErrorIf( !SDL_Init( init_flags ), "SDL_Init failed" );
    throwErrorIf( !TTF_Init(), "TTF_Init failed" );
    printErrorIf( !SDL_InitSubSystem( SDL_INIT_JOYSTICK ), "Initializing joystick subsystem failed" );

    // SDL uses the OS's input delay; there is no API to query or set INPUT_DELAY directly.

    atexit( TTF_Quit );
    atexit( SDL_Quit );
}

static bool SetupRenderTarget()
{
    SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
    display_buffer.reset( SDL_CreateTexture( renderer.get(), SDL_PIXELFORMAT_ARGB8888,
                          SDL_TEXTUREACCESS_TARGET, WindowWidth / scaling_factor, WindowHeight / scaling_factor ) );
    SDL_SetTextureScaleMode( display_buffer.get(), SDL_SCALEMODE_NEAREST );
    if( printErrorIf( !display_buffer, "Failed to create window buffer" ) ) {
        return false;
    }
    if( printErrorIf( !SDL_SetRenderTarget( renderer.get(), display_buffer.get() ),
                      "SDL_SetRenderTarget failed" ) ) {
        return false;
    }
    ClearScreen();

    return true;
}

//Registers, creates, and shows the Window!!
static void WinCreate()
{
    std::string version = string_format( "Cataclysm: Bright Nights - %s", getVersionString() );

    // Common flags used for fulscreen and for windowed
    int window_flags = 0;
    WindowWidth = TERMINAL_WIDTH * fontwidth * scaling_factor;
    WindowHeight = TERMINAL_HEIGHT * fontheight * scaling_factor;
    window_flags |= SDL_WINDOW_RESIZABLE | SDL_WINDOW_HIGH_PIXEL_DENSITY;

#if !defined(__ANDROID__)
    const auto screen_mode = get_option<std::string>( "FULLSCREEN" );
    const auto minimize = get_option<bool>( "MINIMIZE_ON_FOCUS_LOSS" );

    SDL_SetHint( SDL_HINT_VIDEO_MINIMIZE_ON_FOCUS_LOSS, minimize ? "1" : "0" );

    if( screen_mode == "fullscreen" ) {
        window_flags |= SDL_WINDOW_FULLSCREEN;
        fullscreen = true;
    } else if( screen_mode == "windowedbl" ) {
        window_flags |= SDL_WINDOW_FULLSCREEN;
        fullscreen = true;
    } else if( screen_mode == "maximized" ) {
        window_flags |= SDL_WINDOW_MAXIMIZED;
    }
#endif

    int display = std::stoi( get_option<std::string>( "DISPLAY" ) );
    {
        int display_count = 0;
        SDL_DisplayID *displays = SDL_GetDisplays( &display_count );
        if( display < 0 || display >= display_count || !displays ) {
            display = 0;
        }
        SDL_free( displays );
    }

#if defined(__ANDROID__)
    // Bugfix for red screen on Samsung S3/Mali
    // https://forums.libsdl.org/viewtopic.php?t=11445
    SDL_GL_SetAttribute( SDL_GL_RED_SIZE, 5 );
    SDL_GL_SetAttribute( SDL_GL_GREEN_SIZE, 6 );
    SDL_GL_SetAttribute( SDL_GL_BLUE_SIZE, 5 );

    // Fix Back button crash on Android 9
#if defined(SDL_HINT_ANDROID_TRAP_BACK_BUTTON )
    const bool trap_back_button = get_option<bool>( "ANDROID_TRAP_BACK_BUTTON" );
    SDL_SetHint( SDL_HINT_ANDROID_TRAP_BACK_BUTTON, trap_back_button ? "1" : "0" );
#endif

    // Prevent mouse|touch input confusion
    SDL_SetHint( SDL_HINT_MOUSE_TOUCH_EVENTS, "0" );
    SDL_SetHint( SDL_HINT_TOUCH_MOUSE_EVENTS, "0" );
#endif

    ::window.reset( SDL_CreateWindow( version.c_str(), WindowWidth, WindowHeight, window_flags ) );
    throwErrorIf( !::window, "SDL_CreateWindow failed" );
    SDL_SetWindowPosition( ::window.get(), SDL_WINDOWPOS_CENTERED_DISPLAY( display ),
                           SDL_WINDOWPOS_CENTERED_DISPLAY( display ) );
    SDL_StartTextInput( ::window.get() );

#if !defined(__ANDROID__)
    // On Android SDL seems janky in windowed mode so we're fullscreen all the time.
    // Fullscreen mode is now modified so it obeys terminal width/height, rather than
    // overwriting it with this calculation.
    if( fullscreen || ( window_flags & SDL_WINDOW_MAXIMIZED ) ) {
        SDL_GetWindowSize( ::window.get(), &WindowWidth, &WindowHeight );
        // Ignore previous values, use the whole window, but nothing more.
        TERMINAL_WIDTH = WindowWidth / fontwidth / scaling_factor;
        TERMINAL_HEIGHT = WindowHeight / fontheight / scaling_factor;
    }
#endif
    // Initialize framebuffer caches
    reinitialize_framebuffer();

    format = SDL_GetWindowPixelFormat( ::window.get() );
    throwErrorIf( format == SDL_PIXELFORMAT_UNKNOWN, "SDL_GetWindowPixelFormat failed" );

    int renderer_id = -1;
#if !defined(__ANDROID__)
    bool software_renderer = get_option<std::string>( "RENDERER" ).empty();
    std::string renderer_name;
    if( software_renderer ) {
        renderer_name = "software";
    } else {
        renderer_name = get_option<std::string>( "RENDERER" );
    }

    const int numRenderDrivers = SDL_GetNumRenderDrivers();
    for( int i = 0; i < numRenderDrivers; i++ ) {
        const char *name = SDL_GetRenderDriver( i );
        if( name && renderer_name == name ) {
            renderer_id = i;
            DebugLog( DL::Info, DC::Main ) << "Active renderer: " << i << "/" << name;
            break;
        }
    }
#else
    bool software_renderer = get_option<bool>( "SOFTWARE_RENDERING" );
#endif

    if( !software_renderer ) {
        dbg( DL::Info ) << "Attempting to initialize accelerated SDL renderer.";

        const char *renderer_driver = renderer_id >= 0 ? SDL_GetRenderDriver( renderer_id ) : nullptr;
        renderer.reset( SDL_CreateRenderer( ::window.get(), renderer_driver ) );
        if( printErrorIf( !renderer,
                          "Failed to initialize accelerated renderer, falling back to software rendering" ) ) {
            software_renderer = true;
        } else {
            dbg( DL::Info ) << "Initialized SDL with Renderer: " << SDL_GetRendererName( renderer.get() );
            if( get_option<bool>( "VSYNC" ) ) {
                SDL_SetRenderVSync( renderer.get(), 1 );
            }
            if( !SetupRenderTarget() ) {
                dbg( DL::Error ) << "Failed to initialize display buffer under accelerated rendering, "
                                 "falling back to software rendering.";
                software_renderer = true;
                display_buffer.reset();
                renderer.reset();
            }
        }
    }

    if( software_renderer ) {
        renderer.reset( SDL_CreateRenderer( ::window.get(), "software" ) );
        throwErrorIf( !renderer, "Failed to initialize software renderer" );
        throwErrorIf( !SetupRenderTarget(),
                      "Failed to initialize display buffer under software rendering, unable to continue." );
    }

    SDL_SetWindowMinimumSize( ::window.get(), fontwidth * FULL_SCREEN_WIDTH * scaling_factor,
                              fontheight * FULL_SCREEN_HEIGHT * scaling_factor );

#if defined(__ANDROID__)
    // TODO: Not too sure why this works to make fullscreen on Android behave. :/
    if( fullscreen || ( window_flags & SDL_WINDOW_MAXIMIZED ) ) {
        SDL_GetWindowSize( ::window.get(), &WindowWidth, &WindowHeight );
    }

    // Load virtual joystick texture
    touch_joystick = CreateTextureFromSurface( renderer, load_image( "android/joystick.png" ) );
#endif

    ClearScreen();

    // Errors here are ignored, worst case: the option does not work as expected,
    // but that won't crash
    if( get_option<std::string>( "HIDE_CURSOR" ) != "show" && SDL_CursorVisible() ) {
        SDL_HideCursor();
    } else {
        SDL_ShowCursor();
    }

    // Initialize joysticks.
    int numjoy = 0;
    SDL_JoystickID *joystick_ids = SDL_GetJoysticks( &numjoy );

    if( get_option<bool>( "ENABLE_JOYSTICK" ) && numjoy >= 1 ) {
        if( numjoy > 1 ) {
            dbg( DL::Warn ) << "You have more than one gamepads/joysticks plugged in, "
                            "only the first will be used.";
        }
        joystick = SDL_OpenJoystick( joystick_ids[0] );
        printErrorIf( joystick == nullptr, "SDL_OpenJoystick failed" );
        if( joystick ) {
            SDL_SetJoystickEventsEnabled( true );
        }
    } else {
        joystick = nullptr;
    }
    SDL_free( joystick_ids );

    // Set up audio mixer.
    init_sound();

    dbg( DL::Info ) << "USE_COLOR_MODULATED_TEXTURES is set to " <<
                    get_option<bool>( "USE_COLOR_MODULATED_TEXTURES" );
    //initialize the alternate rectangle texture for replacing SDL_RenderFillRect
    if( get_option<bool>( "USE_COLOR_MODULATED_TEXTURES" ) && !software_renderer ) {
        geometry = std::make_unique<ColorModulatedGeometryRenderer>( renderer );
    } else {
        geometry = std::make_unique<DefaultGeometryRenderer>();
    }
}

static void WinDestroy()
{
#if defined(__ANDROID__)
    touch_joystick.reset();
    hud_icons.reset();
#endif

    shutdown_sound();
    tilecontext.reset();

    if( joystick ) {
        SDL_CloseJoystick( joystick );

        joystick = nullptr;
    }
    geometry.reset();
    format = SDL_PIXELFORMAT_UNKNOWN;
    window_pixels.clear();
    display_buffer.reset();
    renderer.reset();
    ::window.reset();
}

/// Converts a color from colorscheme to SDL_Color.
inline const SDL_Color &color_as_sdl( const unsigned char color )
{
    return windowsPalette[color];
}

#if defined(__ANDROID__)
void draw_terminal_size_preview();
void draw_quick_shortcuts();
void draw_virtual_joystick();
void draw_hud();

static bool quick_shortcuts_enabled = true;

// For previewing the terminal size with a transparent rectangle overlay when user is adjusting it in the settings
static int preview_terminal_width = -1;
static int preview_terminal_height = -1;
static Uint64 preview_terminal_change_time = 0;

extern "C" {

    static bool visible_display_frame_dirty = false;
    static bool has_visible_display_frame = false;
    static SDL_Rect visible_display_frame;

    JNIEXPORT void JNICALL Java_org_libsdl_app_SDLActivity_onNativeVisibleDisplayFrameChanged(
        JNIEnv *env, jclass jcls, jint left, jint top, jint right, jint bottom )
    {
        ( void )env; // unused
        ( void )jcls; // unused
        has_visible_display_frame = true;
        visible_display_frame_dirty = true;
        visible_display_frame.x = left;
        visible_display_frame.y = top;
        visible_display_frame.w = right - left;
        visible_display_frame.h = bottom - top;
    }

} // "C"

SDL_FRect get_android_render_rect( float DisplayBufferWidth, float DisplayBufferHeight )
{
    // If the display buffer aspect ratio is wider than the display,
    // draw it at the top of the screen so it doesn't get covered up
    // by the virtual keyboard. Otherwise just center it.
    SDL_FRect dstrect;
    float DisplayBufferAspect = DisplayBufferWidth / static_cast<float>( DisplayBufferHeight );
    float WindowHeightLessShortcuts = static_cast<float>( WindowHeight );
    if( !get_option<bool>( "ANDROID_SHORTCUT_OVERLAP" ) && quick_shortcuts_enabled ) {
        WindowHeightLessShortcuts -= get_option<int>( "ANDROID_SHORTCUT_HEIGHT" );
    }
    float WindowAspect = WindowWidth / static_cast<float>( WindowHeightLessShortcuts );
    if( WindowAspect < DisplayBufferAspect ) {
        dstrect.x = 0;
        dstrect.y = 0;
        dstrect.w = WindowWidth;
        dstrect.h = WindowWidth / DisplayBufferAspect;
    } else {
        dstrect.x = 0.5f * ( WindowWidth - ( WindowHeightLessShortcuts * DisplayBufferAspect ) );
        dstrect.y = 0;
        dstrect.w = WindowHeightLessShortcuts * DisplayBufferAspect;
        dstrect.h = WindowHeightLessShortcuts;
    }

    // Make sure the destination rectangle fits within the visible area
    if( get_option<bool>( "ANDROID_KEYBOARD_SCREEN_SCALE" ) && has_visible_display_frame ) {
        int vdf_right = visible_display_frame.x + visible_display_frame.w;
        int vdf_bottom = visible_display_frame.y + visible_display_frame.h;
        if( vdf_right < dstrect.x + dstrect.w ) {
            dstrect.w = vdf_right - dstrect.x;
        }
        if( vdf_bottom < dstrect.y + dstrect.h ) {
            dstrect.h = vdf_bottom - dstrect.y;
        }
    }
    return dstrect;
}

#endif

void refresh_display()
{
    needupdate = false;
    lastupdate = SDL_GetTicks();

    if( test_mode ) {
        return;
    }

    // Select default target (the window), copy rendered buffer
    // there, present it, select the buffer as target again.
    SetRenderTarget( renderer, nullptr );
    ClearScreen();
#if defined(__ANDROID__)
    SDL_FRect dstrect = get_android_render_rect( TERMINAL_WIDTH * fontwidth,
                        TERMINAL_HEIGHT * fontheight );
    RenderCopy( renderer, display_buffer, nullptr, &dstrect );
#else
    RenderCopy( renderer, display_buffer, nullptr, nullptr );
#endif
#if defined(__ANDROID__)
    draw_terminal_size_preview();
    draw_quick_shortcuts();
    draw_virtual_joystick();
    draw_hud();
#endif
    SDL_RenderPresent( renderer.get() );
    SetRenderTarget( renderer, display_buffer );
}

// only update if the set interval has elapsed
static void try_sdl_update()
{
    Uint64 now = SDL_GetTicks();
    if( now - lastupdate >= interval ) {
        refresh_display();
    } else {
        needupdate = true;
    }
}

//for resetting the render target after updating texture caches in cata_tiles.cpp
void set_displaybuffer_rendertarget()
{
    SetRenderTarget( renderer, display_buffer );
}

static void invalidate_framebuffer( std::vector<curseline> &framebuffer, point p, int width,
                                    int height )
{
    for( int j = 0, fby = p.y; j < height; j++, fby++ ) {
        std::fill_n( framebuffer[fby].chars.begin() + p.x, width, cursecell( "" ) );
    }
}

static void invalidate_framebuffer( std::vector<curseline> &framebuffer )
{
    for( curseline &i : framebuffer ) {
        std::fill_n( i.chars.begin(), i.chars.size(), cursecell( "" ) );
    }
}

void reinitialize_framebuffer( const bool force_invalidate )
{
    static int prev_height = -1;
    static int prev_width = -1;
    //Re-initialize the framebuffer with new values.
    const auto new_height = std::max( { TERMINAL_HEIGHT, OVERMAP_WINDOW_HEIGHT, TERRAIN_WINDOW_HEIGHT } );
    const auto new_width = std::max( { TERMINAL_WIDTH, OVERMAP_WINDOW_WIDTH, TERRAIN_WINDOW_WIDTH } );
    if( new_height != prev_height || new_width != prev_width ) {
        prev_height = new_height;
        prev_width = new_width;
        oversized_framebuffer.resize( new_height );
        for( int i = 0; i < new_height; i++ ) {
            oversized_framebuffer[i].chars.assign( new_width, cursecell( "" ) );
        }
        terminal_framebuffer.resize( new_height );
        for( int i = 0; i < new_height; i++ ) {
            terminal_framebuffer[i].chars.assign( new_width, cursecell( "" ) );
        }
    } else if( force_invalidate ) {
        invalidate_framebuffer( oversized_framebuffer );
        invalidate_framebuffer( terminal_framebuffer );
    }
    if( force_invalidate ) {
        window_pixels.clear();
    }
}

static void invalidate_framebuffer_proportion( cata_cursesport::WINDOW *win )
{
    const int oversized_width = std::max( TERMX, std::max( OVERMAP_WINDOW_WIDTH,
                                          TERRAIN_WINDOW_WIDTH ) );
    const int oversized_height = std::max( TERMY, std::max( OVERMAP_WINDOW_HEIGHT,
                                           TERRAIN_WINDOW_HEIGHT ) );

    // check if the framebuffers/windows have been prepared yet
    if( oversized_height == 0 || oversized_width == 0 ) {
        return;
    }
    if( !g || win == nullptr ) {
        return;
    }
    if( win == g->w_overmap || win == g->w_terrain ) {
        return;
    }

    // track the dimensions for conversion
    const point termpixel( win->pos.x * font->width, win->pos.y * font->height );
    const int termpixel_x2 = termpixel.x + win->width * font->width - 1;
    const int termpixel_y2 = termpixel.y + win->height * font->height - 1;

    if( map_font != nullptr && map_font->width != 0 && map_font->height != 0 ) {
        const int mapfont_x = termpixel.x / map_font->width;
        const int mapfont_y = termpixel.y / map_font->height;
        const int mapfont_x2 = std::min( termpixel_x2 / map_font->width, oversized_width - 1 );
        const int mapfont_y2 = std::min( termpixel_y2 / map_font->height, oversized_height - 1 );
        const int mapfont_width = mapfont_x2 - mapfont_x + 1;
        const int mapfont_height = mapfont_y2 - mapfont_y + 1;
        invalidate_framebuffer( oversized_framebuffer, point( mapfont_x, mapfont_y ), mapfont_width,
                                mapfont_height );
    }

    if( overmap_font != nullptr && overmap_font->width != 0 && overmap_font->height != 0 ) {
        const int overmapfont_x = termpixel.x / overmap_font->width;
        const int overmapfont_y = termpixel.y / overmap_font->height;
        const int overmapfont_x2 = std::min( termpixel_x2 / overmap_font->width, oversized_width - 1 );
        const int overmapfont_y2 = std::min( termpixel_y2 / overmap_font->height,
                                             oversized_height - 1 );
        const int overmapfont_width = overmapfont_x2 - overmapfont_x + 1;
        const int overmapfont_height = overmapfont_y2 - overmapfont_y + 1;
        invalidate_framebuffer( oversized_framebuffer, point( overmapfont_x, overmapfont_y ),
                                overmapfont_width,
                                overmapfont_height );
    }
}

// clear the framebuffer when werase is called on certain windows that don't use the main terminal font
void cata_cursesport::handle_additional_window_clear( WINDOW *win )
{
    if( !g ) {
        return;
    }
    if( win == g->w_terrain || win == g->w_overmap ) {
        invalidate_framebuffer( oversized_framebuffer );
    }
}

void clear_window_area( const catacurses::window &win_ )
{
    cata_cursesport::WINDOW *const win = win_.get<cata_cursesport::WINDOW>();
    geometry->rect( renderer, point( win->pos.x * fontwidth, win->pos.y * fontheight ),
                    win->width * fontwidth, win->height * fontheight, color_as_sdl( catacurses::black ) );
}

static std::optional<std::pair<tripoint_abs_omt, std::string>> get_mission_arrow(
            const inclusive_cuboid<tripoint_abs_omt> &overmap_area, const tripoint_abs_omt &center )
{
    const auto *mission = get_avatar().get_active_mission();
    const bool custom_waypoint_valid = get_avatar().get_custom_mission_target() !=
                                       overmap::invalid_tripoint;
    if( mission == nullptr && !custom_waypoint_valid ) {
        return std::nullopt;
    }
    if( ( mission == nullptr || !mission->has_target() ) && !custom_waypoint_valid ) {
        return std::nullopt;
    }
    tripoint_abs_omt mission_target = custom_waypoint_valid
                                      ? get_avatar().get_custom_mission_target()
                                      : get_avatar().get_active_mission_target();  // Safe here because mission is non-null

    std::string mission_arrow_variant;
    if( overmap_area.contains( mission_target ) ) {
        mission_arrow_variant = "mission_cursor";
        return std::make_pair( mission_target, mission_arrow_variant );
    }

    inclusive_rectangle<point_abs_omt> area_flat( overmap_area.p_min.xy(), overmap_area.p_max.xy() );
    if( area_flat.contains( mission_target.xy() ) ) {
        int area_z = center.z();
        if( mission_target.z() > area_z ) {
            mission_arrow_variant = "mission_arrow_up";
        } else {
            mission_arrow_variant = "mission_arrow_down";
        }
        return std::make_pair( tripoint_abs_omt( mission_target.xy(), area_z ), mission_arrow_variant );
    }

    const std::vector<tripoint_abs_omt> traj = line_to( center,
            tripoint_abs_omt( mission_target.xy(), center.z() ) );

    if( traj.empty() ) {
        debugmsg( "Failed to gen overmap mission trajectory %s %s",
                  center.to_string(), mission_target.to_string() );
        return std::nullopt;
    }

    tripoint_abs_omt arr_pos = traj[0];
    for( auto it = traj.rbegin(); it != traj.rend(); it++ ) {
        if( overmap_area.contains( *it ) ) {
            arr_pos = *it;
            break;
        }
    }

    const int north_border_y = ( overmap_area.p_max.y() - overmap_area.p_min.y() ) / 3;
    const int south_border_y = north_border_y * 2;
    const int west_border_x = ( overmap_area.p_max.x() - overmap_area.p_min.x() ) / 3;
    const int east_border_x = west_border_x * 2;

    tripoint_abs_omt north_pmax( overmap_area.p_max );
    north_pmax.y() = overmap_area.p_min.y() + north_border_y;
    tripoint_abs_omt south_pmin( overmap_area.p_min );
    south_pmin.y() += south_border_y;
    tripoint_abs_omt west_pmax( overmap_area.p_max );
    west_pmax.x() = overmap_area.p_min.x() + west_border_x;
    tripoint_abs_omt east_pmin( overmap_area.p_min );
    east_pmin.x() += east_border_x;

    const inclusive_cuboid<tripoint_abs_omt> north_sector( overmap_area.p_min, north_pmax );
    const inclusive_cuboid<tripoint_abs_omt> south_sector( south_pmin, overmap_area.p_max );
    const inclusive_cuboid<tripoint_abs_omt> west_sector( overmap_area.p_min, west_pmax );
    const inclusive_cuboid<tripoint_abs_omt> east_sector( east_pmin, overmap_area.p_max );

    mission_arrow_variant = "mission_arrow_";
    if( north_sector.contains( arr_pos ) ) {
        mission_arrow_variant += 'n';
    } else if( south_sector.contains( arr_pos ) ) {
        mission_arrow_variant += 's';
    }
    if( west_sector.contains( arr_pos ) ) {
        mission_arrow_variant += 'w';
    } else if( east_sector.contains( arr_pos ) ) {
        mission_arrow_variant += 'e';
    }

    return std::make_pair( tripoint_abs_omt( arr_pos ), mission_arrow_variant );
}

std::string cata_tiles::get_omt_id_rotation_and_subtile(
    const tripoint_abs_omt &omp, int &rota, int &subtile )
{
    auto oter_at = []( const tripoint_abs_omt & p ) {
        const oter_id &cur_ter = ACTIVE_OVERMAP_BUFFER.ter( p );

        if( !uistate.overmap_show_forest_trails &&
            is_ot_match( "forest_trail", cur_ter, ot_match_type::type ) ) {
            return oter_id( "forest" );
        }

        return cur_ter;
    };

    oter_id ot_id = oter_at( omp );
    const oter_t &ot = *ot_id;
    oter_type_id ot_type_id = ot.get_type_id();
    const oter_type_t &ot_type = *ot_type_id;

    if( ot_type.has_connections() ) {
        // This would be for connected terrain

        // get terrain neighborhood
        const oter_type_id neighborhood[4] = {
            oter_at( omp + point_south )->get_type_id(),
            oter_at( omp + point_east )->get_type_id(),
            oter_at( omp + point_west )->get_type_id(),
            oter_at( omp + point_north )->get_type_id()
        };

        char val = 0;

        // populate connection information
        for( int i = 0; i < 4; ++i ) {
            if( ot_type.connects_to( neighborhood[i] ) ) {
                val += 1 << i;
            }
        }

        get_rotation_and_subtile( val, rota, subtile );
    } else {
        // 'Regular', nonlinear terrain only needs to worry about rotation, not
        // subtile
        ot.get_rotation_and_subtile( rota, subtile );
    }

    return ot_type_id.id().str();
}

static point draw_string( Font &font,
                          const SDL_Renderer_Ptr &renderer,
                          const GeometryRenderer_Ptr &geometry,
                          const std::string &str,
                          point p,
                          const unsigned char color )
{
    const char *cstr = str.c_str();
    int len = str.length();
    while( len > 0 ) {
        const uint32_t ch32 = UTF8_getch( &cstr, &len );
        const std::string ch = utf32_to_utf8( ch32 );
        font.OutputChar( renderer, geometry, ch, p, color );
        p.x += mk_wcwidth( ch32 ) * font.width;
    }
    return p;
}

void draw_sdl_text_outlined( const sdl_text_outline_options &opts )
{
    if( !font || !renderer || opts.text.empty() ) { return; }

    const auto outline_thickness = std::max( 0, opts.outline_thickness );
    for( auto y = -outline_thickness; y <= outline_thickness; ++y ) {
        for( auto x = -outline_thickness; x <= outline_thickness; ++x ) {
            if( x != 0 || y != 0 ) {
                draw_string( *font, renderer, geometry, opts.text, opts.pos_pixel + point( x, y ),
                             static_cast<unsigned char>( opts.outline_color ) );
            }
        }
    }
    draw_string( *font, renderer, geometry, opts.text, opts.pos_pixel,
                 static_cast<unsigned char>( opts.text_color ) );
}

void cata_tiles::draw_om( point dest, const tripoint_abs_omt &center_abs_omt, bool blink )
{
    if( !g ) {
        return;
    }

#if defined(__ANDROID__)
    // Attempted bugfix for Google Play crash - prevent divide-by-zero if no tile
    // width/height specified
    if( tile_width == 0 || tile_height == 0 ) {
        return;
    }
#endif

    int width = OVERMAP_WINDOW_TERM_WIDTH * font->width;
    int height = OVERMAP_WINDOW_TERM_HEIGHT * font->height;

    {
        //set clipping to prevent drawing over stuff we shouldn't
        SDL_Rect clipRect = { dest.x, dest.y, width, height };
        printErrorIf( !SDL_SetRenderClipRect( renderer.get(), &clipRect ),
                      "SDL_SetRenderClipRect failed" );

        //fill render area with black to prevent artifacts where no new pixels are drawn
        geometry->rect( renderer, point{ clipRect.x, clipRect.y }, clipRect.w, clipRect.h, SDL_Color() );
    }

    point s;
    get_window_tile_counts( width, height, s.x, s.y );

    op = point( dest.x * fontwidth, dest.y * fontheight );
    // Rounding up to include incomplete tiles at the bottom/right edges
    screentile_width = divide_round_up( width, tile_width );
    screentile_height = divide_round_up( height, tile_height );

    const int min_col = 0;
    const int max_col = s.x;
    const int min_row = 0;
    const int max_row = s.y;
    int height_3d = 0;
    avatar &you = get_avatar();
    const tripoint_abs_omt avatar_pos = you.abs_omt_pos();
    const tripoint_abs_omt corner_NW = center_abs_omt - point( max_col / 2, max_row / 2 );
    const tripoint_abs_omt corner_SE = corner_NW + point( max_col - 1, max_row - 1 );
    const inclusive_cuboid<tripoint_abs_omt> overmap_area( corner_NW, corner_SE );
    // Debug vision allows seeing everything
    const bool has_debug_vision = you.has_trait( trait_id( "DEBUG_NIGHTVISION" ) );
    // sight_points is hoisted for speed reasons.
    const int sight_points = !has_debug_vision ?
                             you.overmap_sight_range( g->light_level( you.bub_pos().z() ) ) :
                             100;
    const bool showhordes = uistate.overmap_show_hordes;
    const bool viewing_weather = ( ( uistate.overmap_debug_weather || uistate.overmap_visible_weather )
                                   && center_abs_omt.z() >= 0 );
    o = corner_NW.xy().reinterpret_as<point_bub_ms>();

    const auto global_omt_to_draw_position = []( const tripoint_abs_omt & omp ) {
        // z position is hardcoded to 0 because the things this will be used to draw should not be skipped
        return tripoint_bub_ms( omp.x(), omp.y(), 0 );
    };
    const auto has_player_label = [&]( const tripoint_abs_omt & pos ) -> bool {
        const auto player_label = overmap_label_note::extract_label( ACTIVE_OVERMAP_BUFFER.note( pos ) );
        return player_label.has_value() && !player_label->empty();
    };
    const auto has_map_label = [&]( const tripoint_abs_omt & pos ) -> bool {
        if( const auto player_label = overmap_label_note::extract_label( ACTIVE_OVERMAP_BUFFER.note( pos ) );
            player_label.has_value() && !player_label->empty() )
        {
            return true;
        }

        const auto &terrain = ACTIVE_OVERMAP_BUFFER.ter( pos );
        if( const auto static_label = overmap_labels::get_label( terrain->get_type_id() );
            static_label.has_value() && !static_label->empty() )
        {
            return true;
        }

        return false;
    };

    // Cache display_oter substitution strings for the active region.
    const regional_settings &active_region_settings = ACTIVE_OVERMAP_BUFFER.get_settings(
                center_abs_omt );
    const bool om_has_display_oter = !active_region_settings.display_oter.is_empty();
    const std::string om_default_oter_str = active_region_settings.default_oter.str();
    const std::string om_display_oter_str = om_has_display_oter
                                            ? active_region_settings.display_oter.str()
                                            : std::string{};

    for( int row = min_row; row < max_row; row++ ) {
        for( int col = min_col; col < max_col; col++ ) {
            const tripoint_abs_omt omp = corner_NW + point( col, row );

            const bool see = has_debug_vision || ACTIVE_OVERMAP_BUFFER.seen( omp );
            const bool los = see && you.overmap_los( omp, sight_points );
            // the full string from the ter_id including _north etc.
            TILE_CATEGORY category = TILE_CATEGORY::C_OVERMAP_TERRAIN;
            std::string id;
            int rotation = 0;
            int subtile = -1;

            if( viewing_weather ) {
                const tripoint_abs_omt omp_sky( omp.xy(), OVERMAP_HEIGHT );
                if( uistate.overmap_debug_weather ||
                    you.overmap_los( omp_sky, sight_points * 2 ) ) {
                    id = overmap_ui::get_weather_at_point( omp_sky.xy() ).c_str();
                    category = TILE_CATEGORY::C_OVERMAP_WEATHER;
                }
            }
            if( id.empty() ) {
                if( see ) {
                    id = get_omt_id_rotation_and_subtile( omp, rotation, subtile );
                    if( om_has_display_oter && id == om_default_oter_str ) {
                        id = om_display_oter_str;
                    }
                } else {
                    id = "unknown_terrain";
                }
            }

            if( overmap_transparency && category != TILE_CATEGORY::C_OVERMAP_WEATHER ) {
                int z_offset = 0;
                while( id == "open_air" ) {
                    z_offset++;
                    const tripoint_abs_omt lower_omp = omp + tripoint( 0, 0, -z_offset );
                    const bool lower_see = has_debug_vision || ACTIVE_OVERMAP_BUFFER.seen( lower_omp );
                    if( !lower_see ) {
                        //actually really strange situation when above overmap is explored, but below one isn't
                        //so let's account for this just in case, drawing highest seen tile
                        z_offset--;
                        break;
                    }
                    id = get_omt_id_rotation_and_subtile( lower_omp, rotation, subtile );
                }
                draw_om_tile_recursively( omp + tripoint( 0, 0, -z_offset ), id, rotation, subtile, z_offset );
            } else {
                const lit_level ll = ACTIVE_OVERMAP_BUFFER.is_explored( omp ) ? lit_level::LOW : lit_level::LIT;

                auto [bgCol, fgCol] = get_overmap_color( ACTIVE_OVERMAP_BUFFER, omp );

                // light level is now used for choosing between grayscale filter and normal lit tiles.
                const tile_search_params tile { id, category, "overmap_terrain", subtile, rotation };
                draw_from_id_string( tile, omp.reinterpret_as<tripoint_bub_ms>(), bgCol, fgCol,
                                     ll, false, 0, false,
                                     height_3d );
            }

            if( blink && uistate.overmap_highlighted_omts.contains( omp ) ) {
                if( tile_iso ) {
                    const tile_search_params tile {"highlight", C_NONE, empty_string, 0, 0};
                    draw_from_id_string( tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                                         lit_level::LIT, false, 0, false );
                } else {
                    SDL_Color c = curses_color_to_SDL( c_pink );
                    c.a = c.a >> 1;
                    auto p = player_to_screen( omp.reinterpret_as<tripoint_bub_ms>().xy() );
                    draw_color_at( c, point_bub_ms( p ), SDL_BLENDMODE_BLEND );
                }
            }

            if( see ) {
                if( blink && uistate.overmap_debug_mongroup ) {
                    const std::vector<mongroup *> mgroups = ACTIVE_OVERMAP_BUFFER.monsters_at( omp );
                    if( !mgroups.empty() ) {
                        const auto horde_it = std::ranges::find_if( mgroups, []( const mongroup * mgp ) {
                            return mgp != nullptr && mgp->horde;
                        } );
                        const mongroup *chosen = horde_it != mgroups.end() ? *horde_it : mgroups.front();
                        if( chosen != nullptr ) {
                            const tile_search_params tile { chosen->type->defaultMonster.str(), C_NONE, empty_string, 0, 0 };
                            draw_from_id_string( tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                                                 lit_level::LIT, false, 0, false );
                        }
                    }
                }
                const auto fallback_horde_id = [&]( const tripoint_abs_omt & pos ) -> std::string {
                    const auto groups = ACTIVE_OVERMAP_BUFFER.monsters_at( pos );
                    const auto horde_it = std::ranges::find_if( groups, []( const mongroup * mgp )
                    {
                        return mgp != nullptr && mgp->horde && mgp->type.is_valid();
                    } );
                    if( horde_it == groups.end() )
                    {
                        return "mon_zombie";
                    }

                    const mongroup *mgp = *horde_it;
                    const MonsterGroup &group = mgp->type.obj();
                    const auto default_id = group.defaultMonster.is_valid()
                    ? group.defaultMonster.str()
                    : std::string( "mon_zombie" );
                    if( group.monsters.empty() )
                    {
                        return default_id;
                    }

                    const auto best_entry = std::ranges::max_element( group.monsters, []( const auto & lhs,
                            const auto & rhs )
                    {
                        return lhs.frequency < rhs.frequency;
                    } );
                    if( best_entry == group.monsters.end() )
                    {
                        return default_id;
                    }
                    return best_entry->name.is_valid() ? best_entry->name.str() : default_id;
                };

                const int horde_size = ACTIVE_OVERMAP_BUFFER.get_horde_size( omp );
                if( showhordes && los && horde_size >= HORDE_VISIBILITY_SIZE ) {
                    // Prefer overmap horde sprites; fall back to a zombie monster sprite if missing.
                    const int clamped_size = std::clamp( horde_size, 1, 90 );
                    const std::string horde_id = string_format( "overmap_horde_%d", clamped_size );
                    if( find_tile_with_season( horde_id ) ) {
                        const tile_search_params tile { horde_id, C_NONE, empty_string, 0, 0 };
                        draw_from_id_string(
                            tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt, lit_level::LIT, false, 0,
                            false );
                    } else {
                        auto fallback_id = fallback_horde_id( omp );
                        if( !find_tile_with_season( fallback_id ) ) {
                            const auto groups = ACTIVE_OVERMAP_BUFFER.monsters_at( omp );
                            const auto horde_it = std::ranges::find_if( groups, []( const mongroup * mgp ) {
                                return mgp != nullptr && mgp->horde && mgp->type.is_valid();
                            } );
                            if( horde_it != groups.end() && ( *horde_it ) != nullptr ) {
                                const MonsterGroup &group = ( *horde_it )->type.obj();
                                if( group.defaultMonster.is_valid() ) {
                                    fallback_id = group.defaultMonster.str();
                                }
                            }
                            if( !find_tile_with_season( fallback_id ) ) {
                                fallback_id = "mon_zombie";
                            }
                        }
                        const tile_search_params tile { fallback_id, C_NONE, empty_string, 0, 0 };
                        draw_from_id_string(
                            tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt, lit_level::LIT, false, 0,
                            false );
                    }
                }
            }

            if( uistate.place_terrain || uistate.place_special ) {
                // Highlight areas that already have been generated
                // TODO: fix point types
                if( ACTIVE_MAPBUFFER.lookup_submap( project_to<coords::sm>( omp ) ) ) {
                    const tile_search_params tile {"highlight", C_NONE, empty_string, 0, 0};
                    draw_from_id_string(
                        tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                        lit_level::LIT, false, 0, false );
                }
            }

            if( blink && ACTIVE_OVERMAP_BUFFER.has_vehicle( omp ) ) {
                const std::string tile_id = find_tile_looks_like( "overmap_remembered_vehicle", C_OVERMAP_NOTE )
                                            ? "overmap_remembered_vehicle"
                                            : "note_c_cyan";
                const tile_search_params tile { tile_id, C_OVERMAP_NOTE, "overmap_note", 0, 0 };
                draw_from_id_string(
                    tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                    lit_level::LIT, false, 0, false );
            }

            if( blink && uistate.overmap_show_map_notes && ACTIVE_OVERMAP_BUFFER.has_note( omp ) &&
                !has_map_label( omp ) ) {

                nc_color ter_color = c_black;
                std::string ter_sym = " ";
                // Display notes in all situations, even when not seen
                std::tie( ter_sym, ter_color, std::ignore ) =
                    overmap_ui::get_note_display_info( ACTIVE_OVERMAP_BUFFER.note( omp ) );

                bool drew_note_sprite = false;
                const std::optional<std::string> note_sprite =
                    overmap_ui::get_note_sprite_id( ACTIVE_OVERMAP_BUFFER.note( omp ) );
                if( note_sprite ) {
                    const tile_search_params sprite_tile { *note_sprite, C_NONE, empty_string, 0, 0 };
                    drew_note_sprite = draw_from_id_string(
                                           sprite_tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                                           lit_level::LIT, false, 0, false );
                }
                if( !drew_note_sprite ) {
                    std::string note_name = "note_" + ter_sym + "_" + string_from_color( ter_color );
                    const tile_search_params tile { note_name, C_OVERMAP_NOTE, "overmap_note", 0, 0 };
                    draw_from_id_string(
                        tile, omp.reinterpret_as<tripoint_bub_ms>(), std::nullopt, std::nullopt,
                        lit_level::LIT, false, 0, false );
                }
            }
        }
    }

    if( uistate.place_terrain ) {
        const oter_str_id &terrain_id = uistate.place_terrain->id;
        const oter_t &terrain = *terrain_id;
        std::string id = terrain.get_type_id().str();
        int rotation;
        int subtile;
        terrain.get_rotation_and_subtile( rotation, subtile );
        const tile_search_params tile { id, C_NONE, empty_string, subtile, rotation };
        draw_from_id_string(
            tile, global_omt_to_draw_position( center_abs_omt ), std::nullopt, std::nullopt,
            lit_level::LOW, true, 0, false );
    }
    if( uistate.place_special ) {
        for( const overmap_special_terrain &s_ter : uistate.place_special->preview_terrains() ) {
            if( s_ter.p.z() == 0 ) {
                const point_rel_omt rp( om_direction::rotate( s_ter.p.xy(), uistate.omedit_rotation ) );
                oter_id rotated_id = s_ter.terrain->get_rotated( uistate.omedit_rotation );
                const oter_t &terrain = *rotated_id;
                std::string id = terrain.get_type_id().str();
                int rotation;
                int subtile;
                terrain.get_rotation_and_subtile( rotation, subtile );

                const tile_search_params tile { id, C_OVERMAP_TERRAIN, "overmap_terrain", 0, rotation };
                draw_from_id_string(
                    tile, global_omt_to_draw_position( center_abs_omt + rp ), std::nullopt, std::nullopt,
                    lit_level::LOW, true, 0, false );
            }
        }
    }

    auto npcs_near_player = ACTIVE_OVERMAP_BUFFER.get_npcs_near_player( sight_points );

    // draw nearby seen npcs
    for( const shared_ptr_fast<npc> &guy : npcs_near_player ) {
        const tripoint_abs_omt &guy_loc = guy->abs_omt_pos();
        if( guy_loc.z() == center_abs_omt.z() && ( has_debug_vision ||
                ACTIVE_OVERMAP_BUFFER.seen( guy_loc ) ) ) {
            draw_entity_with_overlays( *guy, global_omt_to_draw_position( guy_loc ), lit_level::LIT,
                                       height_3d );
        }
    }

    if( you.abs_omt_pos().z() == center_abs_omt.z() ) {
        draw_entity_with_overlays( you, global_omt_to_draw_position( avatar_pos ),
                                   lit_level::LIT, height_3d );
    }

    {
        const tile_search_params tile { "cursor", C_NONE, empty_string, 0, 0 };
        draw_from_id_string(
            tile, global_omt_to_draw_position( center_abs_omt ), std::nullopt, std::nullopt,
            lit_level::LIT, false, 0, false );
    }

    if( blink ) {
        // Draw path for auto-travel
        for( const tripoint_abs_omt &pos : you.omt_path ) {
            const char *id;
            if( pos.z() == center_abs_omt.z() ) {
                id = "overmap_path";
            } else if( pos.z() > center_abs_omt.z() ) {
                id = "overmap_path_above";
            } else {
                id = "overmap_path_below";
            }
            const tile_search_params tile { id, C_NONE, empty_string, 0, 0 };
            draw_from_id_string(
                tile, global_omt_to_draw_position( pos ), std::nullopt, std::nullopt,
                lit_level::LIT, false, 0, false );
        }

        // reduce the area where the map cursor is drawn so it doesn't get cut off
        inclusive_cuboid<tripoint_abs_omt> map_cursor_area = overmap_area;
        map_cursor_area.p_max.y()--;
        const std::optional<std::pair<tripoint_abs_omt, std::string>> mission_arrow =
                    get_mission_arrow( map_cursor_area, center_abs_omt );
        if( mission_arrow ) {
            const tile_search_params tile { mission_arrow->second, C_NONE, empty_string, 0, 0 };
            draw_from_id_string(
                tile, global_omt_to_draw_position( mission_arrow->first ), std::nullopt, std::nullopt,
                lit_level::LIT, false, 0, false );
        }
    }

    if( !viewing_weather && uistate.overmap_show_city_labels ) {
        const auto abs_sm_to_draw_label = [&]( const tripoint_abs_sm & city_pos, const int label_length ) {
            const auto tile_draw_pos = global_omt_to_draw_position( project_to<coords::omt>
                                       ( city_pos ) ) - o;
            point draw_point( tile_draw_pos.x() * tile_width + dest.x,
                              tile_draw_pos.y() * tile_height + dest.y );
            // center text on the tile
            draw_point += point( ( tile_width - label_length * fontwidth ) / 2,
                                 ( tile_height - fontheight ) / 2 );
            return draw_point;
        };

        // draws a black rectangle behind a label for visibility and legibility
        const auto label_bg = [&]( const tripoint_abs_sm & pos, const std::string & name ) {
            const int name_length = utf8_width( name );
            const point draw_pos = abs_sm_to_draw_label( pos, name_length );
            const SDL_Rect clipRect = { draw_pos.x, draw_pos.y, name_length * fontwidth, fontheight };

            geometry->rect( renderer, point{ clipRect.x, clipRect.y }, clipRect.w, clipRect.h, SDL_Color() );

            draw_string( *font, renderer, geometry, name, draw_pos, 11 );
        };

        const auto abs_omt_to_draw_label = [&]( const tripoint_abs_omt & omt_pos, const int label_length ) {
            const auto tile_draw_pos = global_omt_to_draw_position( omt_pos ) - o;
            auto draw_point = point( tile_draw_pos.x() * tile_width + dest.x,
                                     tile_draw_pos.y() * tile_height + dest.y );
            draw_point += point( ( tile_width - label_length * fontwidth ) / 2,
                                 ( tile_height - fontheight ) / 2 );
            return draw_point;
        };

        const auto label_bg_omt = [&]( const tripoint_abs_omt & pos, const std::string & name ) {
            const auto name_length = utf8_width( name );
            const auto draw_pos = abs_omt_to_draw_label( pos, name_length );
            const auto clip_rect = SDL_Rect{
                .x = draw_pos.x,
                .y = draw_pos.y,
                .w = name_length * fontwidth,
                .h = fontheight
            };

            geometry->rect( renderer, point{ clip_rect.x, clip_rect.y }, clip_rect.w, clip_rect.h,
                            SDL_Color() );

            draw_string( *font, renderer, geometry, name, draw_pos, 11 );
        };

        // the tiles on the overmap are overmap tiles, so we need to use
        // coordinate conversions to make sure we're in the right place.
        const int radius = coords::project_to<coords::sm>( tripoint_abs_omt( std::min( max_col, max_row ),
                           0, 0 ) ).x() / 2;

        for( const city_reference &city : ACTIVE_OVERMAP_BUFFER.get_cities_near(
                 coords::project_to<coords::sm>( center_abs_omt ), radius ) ) {
            const tripoint_abs_omt city_center = coords::project_to<coords::omt>( city.abs_sm_pos );
            if( ACTIVE_OVERMAP_BUFFER.seen( city_center ) && overmap_area.contains( city_center ) &&
                !has_player_label( city_center ) ) {
                label_bg( city.abs_sm_pos, city.city->name );
            }
        }

        for( int row = min_row; row < max_row; row++ ) {
            for( int col = min_col; col < max_col; col++ ) {
                const tripoint_abs_omt omt_pos = corner_NW + point( col, row );
                if( !ACTIVE_OVERMAP_BUFFER.seen( omt_pos ) ) {
                    continue;
                }
                auto label_text = std::optional<std::string> {};
                if( const auto player_label =
                        overmap_label_note::extract_label( ACTIVE_OVERMAP_BUFFER.note( omt_pos ) );
                    player_label.has_value() ) {
                    label_text = *player_label;
                } else {
                    const auto &terrain = ACTIVE_OVERMAP_BUFFER.ter( omt_pos );
                    if( const auto static_label = overmap_labels::get_label( terrain->get_type_id() );
                        static_label.has_value() ) {
                        label_text = _( *static_label );
                    }
                }
                if( !label_text.has_value() || label_text->empty() ) {
                    continue;
                }
                if( overmap_area.contains( omt_pos ) ) {
                    label_bg_omt( omt_pos, *label_text );
                }
            }
        }
    }

    std::vector<std::pair<nc_color, std::string>> notes_window_text;

    if( uistate.overmap_show_map_notes ) {
        const std::string &note_text = ACTIVE_OVERMAP_BUFFER.note( center_abs_omt );
        if( !note_text.empty() && !overmap_label_note::is_label_only( note_text ) ) {
            const std::tuple<char, nc_color, size_t> note_info = overmap_ui::get_note_display_info(
                        note_text );
            const size_t pos = std::get<2>( note_info );
            if( pos != std::string::npos ) {
                const auto display_note_text =
                    note_label_utils::strip_label_commands( note_text.substr( pos ) );
                if( !display_note_text.empty() ) {
                    notes_window_text.emplace_back( std::get<1>( note_info ), display_note_text );
                }
            }
            if( ACTIVE_OVERMAP_BUFFER.is_marked_dangerous( center_abs_omt ) ) {
                notes_window_text.emplace_back( c_red, _( "DANGEROUS AREA!" ) );
            }
        }
    }

    if( has_debug_vision || ACTIVE_OVERMAP_BUFFER.seen( center_abs_omt ) ) {
        for( const auto &npc : npcs_near_player ) {
            if( !npc->marked_for_death && npc->abs_omt_pos() == center_abs_omt ) {
                notes_window_text.emplace_back( npc->basic_symbol_color(), npc->name );
            }
        }
    }

    for( auto &v : ACTIVE_OVERMAP_BUFFER.get_vehicle( center_abs_omt ) ) {
        notes_window_text.emplace_back( c_white, v.name );
    }

    if( !notes_window_text.empty() ) {
        constexpr int padding = 2;

        const auto draw_note_text = [&]( point  draw_pos, const std::string & name,
        nc_color & color ) {
            char note_fg_color = color == c_yellow ? 11 :
                                 cata_cursesport::colorpairs[color.to_color_pair_index()].FG;
            return draw_string( *font, renderer, geometry, name, draw_pos, note_fg_color );
        };

        // Find screen coordinates to the right of the center tile
        auto center_sm = coords::project_to<coords::sm>( tripoint_abs_omt( center_abs_omt.x() + 1,
                         center_abs_omt.y(), center_abs_omt.z() ) );
        const auto tile_draw_pos = global_omt_to_draw_position( project_to<coords::omt>
                                   ( center_sm ) ) - o;
        point draw_point( tile_draw_pos.x() * tile_width + dest.x,
                          tile_draw_pos.y() * tile_height + dest.y );
        draw_point += point( padding, padding );

        // Draw notes header. Very simple label at the moment
        nc_color header_color = c_white;
        const std::string header_string = _( "-- Notes: --" );
        SDL_Rect header_background_rect = {
            draw_point.x - padding,
            draw_point.y - padding,
            fontwidth * utf8_width( header_string ) + padding * 2,
            fontheight + padding * 2
        };
        geometry->rect( renderer, point{ header_background_rect.x, header_background_rect.y },
                        header_background_rect.w, header_background_rect.h, SDL_Color{ 0, 0, 0, 175 } );
        draw_note_text( draw_point, header_string, header_color );
        draw_point.y += fontheight + padding * 2;

        const int starting_x = draw_point.x;

        for( auto &line : notes_window_text ) {
            const auto color_segments = split_by_color( line.second );
            std::stack<nc_color> color_stack;
            nc_color default_color = std::get<0>( line );
            color_stack.push( default_color );
            std::vector<std::tuple<nc_color, std::string>> colored_lines;

            draw_point.x = starting_x;

            int line_length = 0;
            for( auto seg : color_segments ) {
                if( seg.empty() ) {
                    continue;
                }

                if( seg[0] == '<' ) {
                    const color_tag_parse_result::tag_type type = update_color_stack(
                                color_stack, seg, report_color_error::no );
                    if( type != color_tag_parse_result::non_color_tag ) {
                        seg = rm_prefix( seg );
                    }
                }

                nc_color &color = color_stack.empty() ? default_color : color_stack.top();
                colored_lines.emplace_back( color, seg );
                line_length += utf8_width( seg );
            }

            // Draw background first for the whole line
            SDL_Rect background_rect = {
                draw_point.x - padding,
                draw_point.y - padding,
                fontwidth *line_length + padding * 2,
                fontheight + padding * 2
            };
            geometry->rect( renderer, point{ background_rect.x, background_rect.y },
                            background_rect.w, background_rect.h, SDL_Color{ 0, 0, 0, 175 } );

            // Draw colored text segments
            for( auto &colored_line : colored_lines ) {
                std::string &text = std::get<1>( colored_line );
                draw_point.x = draw_note_text( draw_point, text, std::get<0>( colored_line ) ).x;
            }

            draw_point.y += fontheight + padding;
        }
    }

    printErrorIf( !SDL_SetRenderClipRect( renderer.get(), nullptr ),
                  "SDL_SetRenderClipRect failed" );
}

static bool draw_window( Font_Ptr &font, const catacurses::window &w, point offset )
{
    if( scaling_factor > 1 ) {
        SDL_SetRenderLogicalPresentation( renderer.get(), WindowWidth / scaling_factor,
                                          WindowHeight / scaling_factor, SDL_LOGICAL_PRESENTATION_STRETCH );
    }

    cata_cursesport::WINDOW *const win = w.get<cata_cursesport::WINDOW>();
    //Keeping track of the last drawn window
    const cata_cursesport::WINDOW *winBuffer = static_cast<cata_cursesport::WINDOW *>
            ( ::winBuffer.lock().get() );
    if( !fontScaleBuffer ) {
        fontScaleBuffer = tilecontext->get_tile_width();
    }
    const int fontScale = tilecontext->get_tile_width();
    //This creates a problem when map_font is different from the regular font
    //Specifically when showing the overmap
    //And in some instances of screen change, i.e. inventory.
    bool oldWinCompatible = false;

    // clear the oversized buffer proportionally
    invalidate_framebuffer_proportion( win );

    // use the oversize buffer when dealing with windows that can have a different font than the main text font
    bool use_oversized_framebuffer = g && ( w == g->w_terrain || w == g->w_overmap );

    std::vector<curseline> &framebuffer = use_oversized_framebuffer ? oversized_framebuffer :
                                          terminal_framebuffer;

    /*
    Let's try to keep track of different windows.
    A number of windows are coexisting on the screen, so don't have to interfere.

    g->w_terrain, g->w_minimap, g->w_HP, g->w_status, g->w_status2, g->w_messages,
     g->w_location, and g->w_minimap, can be buffered if either of them was
     the previous window.

    g->w_overmap and g->w_omlegend are likewise.

    Everything else works on strict equality because there aren't yet IDs for some of them.
    */
    if( g && ( w == g->w_terrain || w == g->w_minimap ) ) {
        if( winBuffer == g->w_terrain || winBuffer == g->w_minimap ) {
            oldWinCompatible = true;
        }
    } else if( g && ( w == g->w_overmap || w == g->w_omlegend ) ) {
        if( winBuffer == g->w_overmap || winBuffer == g->w_omlegend ) {
            oldWinCompatible = true;
        }
    } else {
        if( win == winBuffer ) {
            oldWinCompatible = true;
        }
    }

    const auto paint = curses_paint{
        .renderer = renderer, .geometry = geometry, .font = *font,
        .ascii_lines = get_option<bool>( "USE_DRAW_ASCII_LINES_ROUTINE" ),
    };
    bool update = false;
    for( int j = 0; j < win->height; j++ ) {
        if( !win->line[j].touched ) {
            continue;
        }

        const int fby = win->pos.y + j;
        if( fby >= static_cast<int>( framebuffer.size() ) ) {
            // prevent indexing outside the frame buffer. This might happen for some parts of the window. FIX #28953.
            break;
        }

        update = true;
        win->line[j].touched = false;
        for( int i = 0; i < win->width; i++ ) {
            const int fbx = win->pos.x + i;
            if( fbx >= static_cast<int>( framebuffer[fby].chars.size() ) ) {
                // prevent indexing outside the frame buffer. This might happen for some parts of the window.
                break;
            }

            const cursecell &cell = win->line[j].chars[i];

            const int drawx = offset.x + i * font->width;
            const int drawy = offset.y + j * font->height;
            if( drawx + font->width > WindowWidth || drawy + font->height > WindowHeight ) {
                // Outside of the display area, would not render anyway
                continue;
            }

            // Avoid redrawing an unchanged tile by checking the framebuffer cache
            // TODO: handle caching when drawing normal windows over graphical tiles
            cursecell &oldcell = framebuffer[fby].chars[fbx];

            if( oldWinCompatible && cell == oldcell && fontScale == fontScaleBuffer ) {
                continue;
            }
            oldcell = cell;

            draw_curses_cell( paint, cell, point( drawx, drawy ) );
        }
    }
    win->draw = false; //We drew the window, mark it as so
    //Keeping track of last drawn window and tilemode zoom level
    ::winBuffer = w.weak_ptr();
    fontScaleBuffer = tilecontext->get_tile_width();

    return update;
}

static bool draw_window( Font_Ptr &font, const catacurses::window &w )
{
    cata_cursesport::WINDOW *const win = w.get<cata_cursesport::WINDOW>();
    // Use global font sizes here to make this independent of the
    // font used for this window.
    return draw_window( font, w, point( win->pos.x * ::fontwidth, win->pos.y * ::fontheight ) );
}

void cata_cursesport::curses_drawwindow( const catacurses::window &w )
{
    if( clear_display_buffer_before_redraw ) {
        clear_display_buffer_before_redraw = false;
        SetRenderTarget( renderer, display_buffer );
        ClearScreen();
    }

    if( scaling_factor > 1 ) {
        SDL_SetRenderLogicalPresentation( renderer.get(), WindowWidth / scaling_factor,
                                          WindowHeight / scaling_factor, SDL_LOGICAL_PRESENTATION_STRETCH );
    }
    WINDOW *const win = w.get<WINDOW>();
    bool update = false;
    if( g && w == g->w_terrain && use_tiles ) {
        // color blocks overlay; drawn on top of tiles and on top of overlay strings (if any).
        color_block_overlay_container color_blocks;

        // Strings with colors do be drawn with map_font on top of tiles.
        std::multimap<point, formatted_text> overlay_strings;

        // game::w_terrain can be drawn by the tilecontext.
        // skip the normal drawing code for it.
        tilecontext->draw(
            point( win->pos.x * fontwidth, win->pos.y * fontheight ),
            g->ter_view_p,
            TERRAIN_WINDOW_TERM_WIDTH * font->width,
            TERRAIN_WINDOW_TERM_HEIGHT * font->height,
            overlay_strings,
            color_blocks );

        // color blocks overlay
        if( !color_blocks.second.empty() ) {
            SDL_BlendMode blend_mode;
            GetRenderDrawBlendMode( renderer, blend_mode ); // save the current blend mode
            SetRenderDrawBlendMode( renderer, color_blocks.first ); // set the new blend mode
            for( const auto &e : color_blocks.second ) {
                geometry->rect( renderer, e.first, tilecontext->get_tile_width(),
                                tilecontext->get_tile_height(), e.second );
            }
            SetRenderDrawBlendMode( renderer, blend_mode ); // set the old blend mode
        }

        // overlay strings
        point prev_coord;
        int x_offset = 0;
        int alignment_offset = 0;
        for( const auto &iter : overlay_strings ) {
            const point coord = iter.first;
            const formatted_text ft = iter.second;
            const utf8_wrapper text( ft.text );

            // Strings at equal coords are displayed sequentially.
            if( coord != prev_coord ) {
                x_offset = 0;
            }

            // Calculate length of all strings in sequence to align them.
            if( x_offset == 0 ) {
                int full_text_length = 0;
                const auto range = overlay_strings.equal_range( coord );
                for( auto ri = range.first; ri != range.second; ++ri ) {
                    utf8_wrapper rt( ri->second.text );
                    full_text_length += rt.display_width();
                }

                alignment_offset = 0;
                if( ft.alignment == text_alignment::center ) {
                    alignment_offset = full_text_length / 2;
                } else if( ft.alignment == text_alignment::right ) {
                    alignment_offset = full_text_length - 1;
                }
            }

            int width = 0;
            for( size_t i = 0; i < text.size(); ++i ) {
                const int x0 = win->pos.x * fontwidth;
                const int y0 = win->pos.y * fontheight;
                const int x = x0 + ( x_offset - alignment_offset + width ) * map_font->width + coord.x;
                const int y = y0 + coord.y;

                // Clip to window bounds.
                if( x < x0 || x > x0 + ( TERRAIN_WINDOW_TERM_WIDTH - 1 ) * font->width
                    || y < y0 || y > y0 + ( TERRAIN_WINDOW_TERM_HEIGHT - 1 ) * font->height ) {
                    continue;
                }

                const uint32_t ch = text.at( i );
                const auto glyph = utf32_to_utf8( ch );
                const bool outlined_white = ft.color == catacurses::white ||
                                            ft.color == catacurses::white + 8;

                if( outlined_white ) {
                    static constexpr std::array<point, 4> outline_offsets = {
                        point_east,
                        point_north,
                        point_west,
                        point_south,
                    };
                    for( const point &offset : outline_offsets ) {
                        map_font->OutputChar( renderer, geometry, glyph,
                                              point( x + offset.x, y + offset.y ),
                                              catacurses::black );
                    }
                }

                map_font->OutputChar( renderer, geometry, glyph, point( x, y ), ft.color );
                width += mk_wcwidth( ch );
            }

            prev_coord = coord;
            x_offset = width;
        }

        invalidate_framebuffer( terminal_framebuffer, win->pos,
                                TERRAIN_WINDOW_TERM_WIDTH, TERRAIN_WINDOW_TERM_HEIGHT );

        update = true;
    } else if( g && w == g->w_terrain && map_font ) {
        // When the terrain updates, predraw a black space around its edge
        // to keep various former interface elements from showing through the gaps

        //calculate width differences between map_font and font
        int partial_width = std::max( TERRAIN_WINDOW_TERM_WIDTH * fontwidth - TERRAIN_WINDOW_WIDTH *
                                      map_font->width, 0 );
        int partial_height = std::max( TERRAIN_WINDOW_TERM_HEIGHT * fontheight - TERRAIN_WINDOW_HEIGHT *
                                       map_font->height, 0 );
        //Gap between terrain and lower window edge
        if( partial_height > 0 ) {
            geometry->rect( renderer, point( win->pos.x * map_font->width,
                                             ( win->pos.y + TERRAIN_WINDOW_HEIGHT ) * map_font->height ),
                            TERRAIN_WINDOW_WIDTH * map_font->width + partial_width, partial_height,
                            color_as_sdl( catacurses::black ) );
        }
        //Gap between terrain and sidebar
        if( partial_width > 0 ) {
            geometry->rect( renderer, point( ( win->pos.x + TERRAIN_WINDOW_WIDTH ) * map_font->width,
                                             win->pos.y * map_font->height ),
                            partial_width,
                            TERRAIN_WINDOW_HEIGHT * map_font->height + partial_height,
                            color_as_sdl( catacurses::black ) );
        }
        // Special font for the terrain window
        update = draw_window( map_font, w );
    } else if( g && w == g->w_overmap && use_tiles && use_tiles_overmap ) {
        overmap_tilecontext->draw_om( win->pos, overmap_ui::redraw_info.center,
                                      overmap_ui::redraw_info.blink );
        update = true;
    } else if( g && w == g->w_overmap && overmap_font ) {
        // Special font for the terrain window
        update = draw_window( overmap_font, w );
    } else if( g && w == g->w_pixel_minimap && pixel_minimap_option ) {
        // ensure the space the minimap covers is "dirtied".
        // this is necessary when it's the only part of the sidebar being drawn
        // TODO: Figure out how to properly make the minimap code do whatever it is this does
        draw_window( font, w );

        // Make sure the entire minimap window is black before drawing.
        clear_window_area( w );
        tilecontext->draw_minimap(
            point( win->pos.x * fontwidth, win->pos.y * fontheight ),
            tripoint_bub_ms( g->u.bub_pos().xy(), g->ter_view_p.z() ),
            win->width * font->width, win->height * font->height );
        update = true;

    } else if( win->cache_pixels ) {
        // present only when a line was touched, as draw_window() does
        update = std::ranges::any_of( win->line, &curseline::touched );
        invalidate_framebuffer_proportion( win );
        window_pixels.draw( {
            .renderer = renderer, .geometry = geometry, .font = *font,
            .ascii_lines = get_option<bool>( "USE_DRAW_ASCII_LINES_ROUTINE" ),
        }, *win, point( win->pos.x * fontwidth, win->pos.y * fontheight ) );
        // other windows skip cells that the framebuffer says are already on screen
        for( int j = 0; j < win->height && win->pos.y + j < static_cast<int>( terminal_framebuffer.size() );
             j++ ) {
            win->line[j].touched = false;
            auto &row = terminal_framebuffer[win->pos.y + j].chars;
            for( int i = 0; i < win->width && win->pos.x + i < static_cast<int>( row.size() ); i++ ) {
                row[win->pos.x + i] = win->line[j].chars[i];
            }
        }
        win->draw = false;
        // record the last drawn window, as draw_window() does
        ::winBuffer = w.weak_ptr();
    } else {
        // Either not using tiles (tilecontext) or not the w_terrain window.
        update = draw_window( font, w );
    }
    if( update ) {
        needupdate = true;
    }
}

auto cache_window_pixels( const catacurses::window &w ) -> void
{
    w.get<cata_cursesport::WINDOW>()->cache_pixels = true;
}

static int alt_buffer = 0;
static bool alt_down = false;

static void begin_alt_code()
{
    alt_buffer = 0;
    alt_down = true;
}

static bool add_alt_code( char c )
{
    if( alt_down ) {
        if( c >= '0' && c <= '9' ) {
            alt_buffer = alt_buffer * 10 + ( c - '0' );
        }

        // Hardcoded alt-tab check. TODO: Handle alt keys properly
        if( c == '\t' ) {
            return true;
        }
    }
    return false;
}

static int end_alt_code()
{
    alt_down = false;
    return alt_buffer;
}

static int HandleDPad()
{
    // Check if we have a gamepad d-pad event.
    if( SDL_GetJoystickHat( joystick, 0 ) != SDL_HAT_CENTERED ) {
        // When someone tries to press a diagonal, they likely will
        // press a single direction first. Wait a few milliseconds to
        // give them time to press both of the buttons for the diagonal.
        int button = SDL_GetJoystickHat( joystick, 0 );
        int lc = ERR;
        if( button == SDL_HAT_LEFT ) {
            lc = JOY_LEFT;
        } else if( button == SDL_HAT_DOWN ) {
            lc = JOY_DOWN;
        } else if( button == SDL_HAT_RIGHT ) {
            lc = JOY_RIGHT;
        } else if( button == SDL_HAT_UP ) {
            lc = JOY_UP;
        } else if( button == SDL_HAT_LEFTUP ) {
            lc = JOY_LEFTUP;
        } else if( button == SDL_HAT_LEFTDOWN ) {
            lc = JOY_LEFTDOWN;
        } else if( button == SDL_HAT_RIGHTUP ) {
            lc = JOY_RIGHTUP;
        } else if( button == SDL_HAT_RIGHTDOWN ) {
            lc = JOY_RIGHTDOWN;
        }

        if( delaydpad == std::numeric_limits<Uint64>::max() ) {
            delaydpad = SDL_GetTicks() + dpad_delay;
            queued_dpad = lc;
        }

        // Okay it seems we're ready to process.
        if( SDL_GetTicks() > delaydpad ) {

            if( lc != ERR ) {
                if( dpad_continuous && ( lc & lastdpad ) == 0 ) {
                    // Continuous movement should only work in the same or similar directions.
                    dpad_continuous = false;
                    lastdpad = lc;
                    return 0;
                }

                last_input = input_event( lc, input_event_t::gamepad );
                lastdpad = lc;
                queued_dpad = ERR;

                if( !dpad_continuous ) {
                    delaydpad = SDL_GetTicks() + 200;
                    dpad_continuous = true;
                } else {
                    delaydpad = SDL_GetTicks() + 60;
                }
                return 1;
            }
        }
    } else {
        dpad_continuous = false;
        delaydpad = std::numeric_limits<Uint64>::max();

        // If we didn't hold it down for a while, just
        // fire the last registered press.
        if( queued_dpad != ERR ) {
            last_input = input_event( queued_dpad, input_event_t::gamepad );
            queued_dpad = ERR;
            return 1;
        }
    }

    return 0;
}

static SDL_Keycode sdl_keycode_opposite_arrow( SDL_Keycode key )
{
    switch( key ) {
        case SDLK_UP:
            return SDLK_DOWN;
        case SDLK_DOWN:
            return SDLK_UP;
        case SDLK_LEFT:
            return SDLK_RIGHT;
        case SDLK_RIGHT:
            return SDLK_LEFT;
    }
    return 0;
}

static bool sdl_keycode_is_arrow( SDL_Keycode key )
{
    return static_cast<bool>( sdl_keycode_opposite_arrow( key ) );
}

static int arrow_combo_to_numpad( SDL_Keycode mod, SDL_Keycode key )
{
    if( ( mod == SDLK_UP    && key == SDLK_RIGHT ) ||
        ( mod == SDLK_RIGHT && key == SDLK_UP ) ) {
        return KEY_NUM( 9 );
    }
    if( ( mod == SDLK_UP    && key == SDLK_UP ) ) {
        return KEY_NUM( 8 );
    }
    if( ( mod == SDLK_UP    && key == SDLK_LEFT ) ||
        ( mod == SDLK_LEFT  && key == SDLK_UP ) ) {
        return KEY_NUM( 7 );
    }
    if( ( mod == SDLK_RIGHT && key == SDLK_RIGHT ) ) {
        return KEY_NUM( 6 );
    }
    if( mod == sdl_keycode_opposite_arrow( key ) ) {
        return KEY_NUM( 5 );
    }
    if( ( mod == SDLK_LEFT  && key == SDLK_LEFT ) ) {
        return KEY_NUM( 4 );
    }
    if( ( mod == SDLK_DOWN  && key == SDLK_RIGHT ) ||
        ( mod == SDLK_RIGHT && key == SDLK_DOWN ) ) {
        return KEY_NUM( 3 );
    }
    if( ( mod == SDLK_DOWN  && key == SDLK_DOWN ) ) {
        return KEY_NUM( 2 );
    }
    if( ( mod == SDLK_DOWN  && key == SDLK_LEFT ) ||
        ( mod == SDLK_LEFT  && key == SDLK_DOWN ) ) {
        return KEY_NUM( 1 );
    }
    return 0;
}

static int arrow_combo_modifier = 0;

static int handle_arrow_combo( SDL_Keycode key )
{
    if( !arrow_combo_modifier ) {
        arrow_combo_modifier = key;
        return 0;
    }
    return arrow_combo_to_numpad( arrow_combo_modifier, key );
}

static void end_arrow_combo()
{
    arrow_combo_modifier = 0;
}

/**
 * Translate SDL key codes to key identifiers used by ncurses, this
 * allows the input_manager to only consider those.
 * @return 0 if the input can not be translated (unknown key?),
 * -1 when a ALT+number sequence has been started,
 * or something that a call to ncurses getch would return.
 */
static int sdl_keysym_to_curses( const SDL_Keycode sym, const SDL_Keymod mod )
{
    if( sym >= SDLK_KP_1 && sym <= SDLK_KP_0 ) {
        return 0;
    }

    const std::string diag_mode = get_option<std::string>( "DIAG_MOVE_WITH_MODIFIERS_MODE" );

    if( diag_mode == "mode1" ) {
        if( mod & SDL_KMOD_CTRL && sdl_keycode_is_arrow( sym ) ) {
            return handle_arrow_combo( sym );
        } else {
            end_arrow_combo();
        }
    }

    if( diag_mode == "mode2" ) {
        //Shift + Cursor Arrow (diagonal clockwise)
        if( mod & SDL_KMOD_SHIFT ) {
            switch( sym ) {
                case SDLK_LEFT:
                    return inp_mngr.get_first_char_for_action( "LEFTUP" );
                case SDLK_RIGHT:
                    return inp_mngr.get_first_char_for_action( "RIGHTDOWN" );
                case SDLK_UP:
                    return inp_mngr.get_first_char_for_action( "RIGHTUP" );
                case SDLK_DOWN:
                    return inp_mngr.get_first_char_for_action( "LEFTDOWN" );
            }
        }
        //Ctrl + Cursor Arrow (diagonal counter-clockwise)
        if( mod & SDL_KMOD_CTRL ) {
            switch( sym ) {
                case SDLK_LEFT:
                    return inp_mngr.get_first_char_for_action( "LEFTDOWN" );
                case SDLK_RIGHT:
                    return inp_mngr.get_first_char_for_action( "RIGHTUP" );
                case SDLK_UP:
                    return inp_mngr.get_first_char_for_action( "LEFTUP" );
                case SDLK_DOWN:
                    return inp_mngr.get_first_char_for_action( "RIGHTDOWN" );
            }
        }
    }

    if( diag_mode == "mode3" ) {
        //Shift + Cursor Left/RightArrow
        if( mod & SDL_KMOD_SHIFT ) {
            switch( sym ) {
                case SDLK_LEFT:
                    return inp_mngr.get_first_char_for_action( "LEFTUP" );
                case SDLK_RIGHT:
                    return inp_mngr.get_first_char_for_action( "RIGHTUP" );
            }
        }
        //Ctrl + Cursor Left/Right Arrow
        if( mod & SDL_KMOD_CTRL ) {
            switch( sym ) {
                case SDLK_LEFT:
                    return inp_mngr.get_first_char_for_action( "LEFTDOWN" );
                case SDLK_RIGHT:
                    return inp_mngr.get_first_char_for_action( "RIGHTDOWN" );
            }
        }
    }

    if( mod & SDL_KMOD_CTRL && sym >= 'a' && sym <= 'z' ) {
        // ASCII ctrl codes, ^A through ^Z.
        return sym - 'a' + '\1';
    }
    switch( sym ) {
        // This is special: allow entering a Unicode character with ALT+number
        case SDLK_RALT:
        case SDLK_LALT:
            begin_alt_code();
            return -1;
        // The following are simple translations:
        case SDLK_KP_ENTER:
        case SDLK_RETURN:
        case SDLK_RETURN2:
            return '\n';
        case SDLK_BACKSPACE:
        case SDLK_KP_BACKSPACE:
            return KEY_BACKSPACE;
        case SDLK_DELETE:
            return KEY_DC;
        case SDLK_ESCAPE:
            return KEY_ESCAPE;
        case SDLK_TAB:
            if( mod & SDL_KMOD_SHIFT ) {
                return KEY_BTAB;
            }
            return '\t';
        case SDLK_LEFT:
            return KEY_LEFT;
        case SDLK_RIGHT:
            return KEY_RIGHT;
        case SDLK_UP:
            return KEY_UP;
        case SDLK_DOWN:
            return KEY_DOWN;
        case SDLK_PAGEUP:
            return KEY_PPAGE;
        case SDLK_PAGEDOWN:
            return KEY_NPAGE;
        case SDLK_HOME:
            return KEY_HOME;
        case SDLK_END:
            return KEY_END;
        case SDLK_F1:
            return KEY_F( 1 );
        case SDLK_F2:
            return KEY_F( 2 );
        case SDLK_F3:
            return KEY_F( 3 );
        case SDLK_F4:
            return KEY_F( 4 );
        case SDLK_F5:
            return KEY_F( 5 );
        case SDLK_F6:
            return KEY_F( 6 );
        case SDLK_F7:
            return KEY_F( 7 );
        case SDLK_F8:
            return KEY_F( 8 );
        case SDLK_F9:
            return KEY_F( 9 );
        case SDLK_F10:
            return KEY_F( 10 );
        case SDLK_F11:
            return KEY_F( 11 );
        case SDLK_F12:
            return KEY_F( 12 );
        case SDLK_F13:
            return KEY_F( 13 );
        case SDLK_F14:
            return KEY_F( 14 );
        case SDLK_F15:
            return KEY_F( 15 );
        // Every other key is ignored as there is no curses constant for it.
        // TODO: add more if you find more.
        default:
            return 0;
    }
}

bool handle_resize( int w, int h )
{
    if( ( w != WindowWidth ) || ( h != WindowHeight ) ) {
        WindowWidth = w;
        WindowHeight = h;
        TERMINAL_WIDTH = WindowWidth / fontwidth / scaling_factor;
        TERMINAL_HEIGHT = WindowHeight / fontheight / scaling_factor;
        reinitialize_framebuffer( true );
        catacurses::stdscr = catacurses::newwin( TERMINAL_HEIGHT, TERMINAL_WIDTH, point_zero );
        throwErrorIf( !SetupRenderTarget(), "SetupRenderTarget failed" );
        game_ui::init_ui();
        ui_manager::screen_resized();
        return true;
    }
    return false;
}

void resize_term( const int cell_w, const int cell_h )
{
    int w = cell_w * fontwidth * scaling_factor;
    int h = cell_h * fontheight * scaling_factor;
    SDL_SetWindowSize( window.get(), w, h );
    SDL_GetWindowSize( window.get(), &w, &h );
    handle_resize( w, h );
}

void toggle_fullscreen_window()
{
    static int restore_win_w = get_option<int>( "TERMINAL_X" ) * fontwidth * scaling_factor;
    static int restore_win_h = get_option<int>( "TERMINAL_Y" ) * fontheight * scaling_factor;

    if( fullscreen ) {
        if( printErrorIf( !SDL_SetWindowFullscreen( window.get(), false ),
                          "SDL_SetWindowFullscreen failed" ) ) {
            return;
        }
        SDL_RestoreWindow( window.get() );
        SDL_SetWindowSize( window.get(), restore_win_w, restore_win_h );
        SDL_SetWindowMinimumSize( window.get(), fontwidth * FULL_SCREEN_WIDTH * scaling_factor,
                                  fontheight * FULL_SCREEN_HEIGHT * scaling_factor );
    } else {
        restore_win_w = WindowWidth;
        restore_win_h = WindowHeight;
        SDL_SetWindowFullscreenMode( window.get(), nullptr );
        if( printErrorIf( !SDL_SetWindowFullscreen( window.get(), true ),
                          "SDL_SetWindowFullscreen failed" ) ) {
            return;
        }
    }
    int nw = 0;
    int nh = 0;
    SDL_GetWindowSize( window.get(), &nw, &nh );
    handle_resize( nw, nh );
    fullscreen = !fullscreen;
}

#if defined(__ANDROID__)
static float finger_down_x = -1.0f; // in pixels
static float finger_down_y = -1.0f; // in pixels
static float finger_curr_x = -1.0f; // in pixels
static float finger_curr_y = -1.0f; // in pixels
static float second_finger_down_x = -1.0f; // in pixels
static float second_finger_down_y = -1.0f; // in pixels
static float second_finger_curr_x = -1.0f; // in pixels
static float second_finger_curr_y = -1.0f; // in pixels
// when did the first finger start touching the screen? 0 if not touching, otherwise the time in milliseconds.
static Uint64 finger_down_time = 0;
// the last time we repeated input for a finger hold, 0 if not touching, otherwise the time in milliseconds.
static Uint64 finger_repeat_time = 0;
// the last time a single tap was detected. used for double-tap detection.
static Uint64 last_tap_time = 0;
// when did the hardware back button start being pressed? 0 if not touching, otherwise the time in milliseconds.
static Uint64 ac_back_down_time = 0;
// has a second finger touched the screen while the first was touching?
static bool is_two_finger_touch = false;
// did this touch start on a quick shortcut?
static bool is_quick_shortcut_touch = false;
// did this touch start on the upper-left action button (or while its menu was open)?
static bool is_hud_touch = false;
static bool quick_shortcuts_toggle_handled = false;
// the current finger repeat delay - will be somewhere between the min/max values depending on user input
Uint64 finger_repeat_delay = 500;
// should we make sure the sdl surface is visible? set to true whenever the SDL window is shown.
static bool needs_sdl_surface_visibility_refresh = true;

// Quick shortcuts container: maps the touch input context category (std::string) to a std::list of input_events.
using quick_shortcuts_t = std::list<input_event>;
std::map<std::string, quick_shortcuts_t> quick_shortcuts_map;

// A copy of the last known input_context from the input manager. It's important this is a copy, as there are times
// the input manager has an empty input_context (eg. when player is moving over slow objects) and we don't want our
// quick shortcuts to disappear momentarily.
input_context touch_input_context;

std::string get_quick_shortcut_name( const std::string &category )
{
    if( category == "DEFAULTMODE" &&
        g->check_zone( zone_type_id( "NO_AUTO_PICKUP" ), g->u.bub_pos() ) &&
        get_option<bool>( "ANDROID_SHORTCUT_ZONE" ) ) {
        return "DEFAULTMODE____SHORTCUTS";
    }
    return category;
}

float android_get_display_density()
{
    JNIEnv *env = static_cast< JNIEnv *>( SDL_GetAndroidJNIEnv() );
    jobject activity = static_cast<jobject>( SDL_GetAndroidActivity() );
    jclass clazz( env->GetObjectClass( activity ) );
    jmethodID method_id = env->GetMethodID( clazz, "getDisplayDensity", "()F" );
    jfloat ans = env->CallFloatMethod( activity, method_id );
    env->DeleteLocalRef( activity );
    env->DeleteLocalRef( clazz );
    return ans;
}

// given the active quick shortcuts, returns the dimensions of each quick shortcut button.
void get_quick_shortcut_dimensions( quick_shortcuts_t &qsl, float &border, float &width,
                                    float &height )
{
    const float shortcut_dimensions_authored_density = 3.0f; // 480p xxhdpi
    float screen_density_scale = android_get_display_density() / shortcut_dimensions_authored_density;
    border = std::floor( screen_density_scale * get_option<int>( "ANDROID_SHORTCUT_BORDER" ) );
    width = std::floor( screen_density_scale * get_option<int>( "ANDROID_SHORTCUT_WIDTH_MAX" ) );
    float min_width = std::floor( screen_density_scale * std::min(
                                      get_option<int>( "ANDROID_SHORTCUT_WIDTH_MIN" ),
                                      get_option<int>( "ANDROID_SHORTCUT_WIDTH_MAX" ) ) );
    float usable_window_width = WindowWidth * get_option<int>( "ANDROID_SHORTCUT_SCREEN_PERCENTAGE" ) *
                                0.01f;
    if( width * qsl.size() > usable_window_width ) {
        width *= usable_window_width / ( width * qsl.size() );
        if( width < min_width ) {
            width = min_width;
        }
    }
    width = std::floor( width );
    height = std::floor( screen_density_scale * get_option<int>( "ANDROID_SHORTCUT_HEIGHT" ) );
}

// Returns the quick shortcut (if any) under the finger's current position, or finger down position if down == true
input_event *get_quick_shortcut_under_finger( bool down = false )
{

    if( !quick_shortcuts_enabled ) {
        return nullptr;
    }

    quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name(
                                 touch_input_context.get_category() )];

    float border, width, height;
    get_quick_shortcut_dimensions( qsl, border, width, height );

    float finger_y = down ? finger_down_y : finger_curr_y;
    if( finger_y < WindowHeight - height ) {
        return nullptr;
    }

    int i = 0;
    bool shortcut_right = get_option<std::string>( "ANDROID_SHORTCUT_POSITION" ) == "right";
    float finger_x = down ? finger_down_x : finger_curr_x;
    for( std::list<input_event>::iterator it = qsl.begin(); it != qsl.end(); ++it ) {
        if( ( i + 1 ) * width > WindowWidth * get_option<int>( "ANDROID_SHORTCUT_SCREEN_PERCENTAGE" ) *
            0.01f ) {
            continue;
        }
        i++;
        if( shortcut_right ) {
            if( finger_x > WindowWidth - ( i * width ) ) {
                return &( *it );
            }
        } else {
            if( finger_x < i * width ) {
                return &( *it );
            }
        }
    }

    return nullptr;
}

// when pre-populating a quick shortcut list with defaults, ignore these actions (since they're all handleable by native touch operations)
bool ignore_action_for_quick_shortcuts( const std::string &action )
{
    return ( action == "UP"
             || action == "DOWN"
             || action == "LEFT"
             || action == "RIGHT"
             || action == "LEFTUP"
             || action == "LEFTDOWN"
             || action == "RIGHTUP"
             || action == "RIGHTDOWN"
             || action == "QUIT"
             || action == "CONFIRM"
             || action == "MOVE_SINGLE_ITEM" // maps to ENTER
             || action == "MOVE_ARMOR" // maps to ENTER
             || action == "ANY_INPUT"
             || action ==
             "DELETE_TEMPLATE" // strictly we shouldn't have this one, but I don't like seeing the "d" on the main menu by default. :)
           );
}

// Adds a quick shortcut to a quick_shortcut list, setting shortcut_last_used_action_counter accordingly.
void add_quick_shortcut( quick_shortcuts_t &qsl, input_event &event, bool back,
                         bool reset_shortcut_last_used_action_counter )
{
    if( reset_shortcut_last_used_action_counter ) {
        event.shortcut_last_used_action_counter =
            g->get_user_action_counter();    // only used for DEFAULTMODE
    }
    if( back ) {
        qsl.push_back( event );
    } else {
        qsl.push_front( event );
    }
}

// Given a quick shortcut list and a specific key, move that key to the front or back of the list.
void reorder_quick_shortcut( quick_shortcuts_t &qsl, int key, bool back )
{
    for( const auto &event : qsl ) {
        if( event.get_first_input() == key ) {
            input_event event_copy = event;
            qsl.remove( event );
            add_quick_shortcut( qsl, event_copy, back, false );
            break;
        }
    }
}

void reorder_quick_shortcuts( quick_shortcuts_t &qsl )
{
    // Do some manual reordering to make transitions between input contexts more consistent
    // Desired order of keys: < > BACKTAB TAB PPAGE NPAGE . . . . ?
    bool shortcut_right = get_option<std::string>( "ANDROID_SHORTCUT_POSITION" ) == "right";
    if( shortcut_right ) {
        reorder_quick_shortcut( qsl, KEY_PPAGE, false ); // paging control
        reorder_quick_shortcut( qsl, KEY_NPAGE, false );
        reorder_quick_shortcut( qsl, KEY_BTAB, false ); // secondary tabs after that
        reorder_quick_shortcut( qsl, '\t', false );
        reorder_quick_shortcut( qsl, '<', false ); // tabs next
        reorder_quick_shortcut( qsl, '>', false );
        reorder_quick_shortcut( qsl, '?', false ); // help at the start
    } else {
        reorder_quick_shortcut( qsl, KEY_NPAGE, false );
        reorder_quick_shortcut( qsl, KEY_PPAGE, false ); // paging control
        reorder_quick_shortcut( qsl, '\t', false );
        reorder_quick_shortcut( qsl, KEY_BTAB, false ); // secondary tabs after that
        reorder_quick_shortcut( qsl, '>', false );
        reorder_quick_shortcut( qsl, '<', false ); // tabs next
        reorder_quick_shortcut( qsl, '?', false ); // help at the start
    }
}

int choose_best_key_for_action( const std::string &action, const std::string &category )
{
    const std::vector<input_event> &events = inp_mngr.get_input_for_action( action, category );
    int best_key = -1;
    for( const auto &events_event : events ) {
        if( events_event.type == input_event_t::keyboard && events_event.sequence.size() == 1 ) {
            bool is_ascii_char = isprint( events_event.sequence.front() ) &&
                                 events_event.sequence.front() < 0xFF;
            bool is_best_ascii_char = best_key >= 0 && isprint( best_key ) && best_key < 0xFF;
            if( best_key < 0 || ( is_ascii_char && !is_best_ascii_char ) ) {
                best_key = events_event.sequence.front();
            }
        }
    }
    return best_key;
}

bool add_key_to_quick_shortcuts( int key, const std::string &category, bool back )
{
    if( key > 0 ) {
        quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name( category )];
        input_event event = input_event( key, input_event_t::keyboard );
        quick_shortcuts_t::iterator it = std::find( qsl.begin(), qsl.end(), event );
        if( it != qsl.end() ) { // already exists
            ( *it ).shortcut_last_used_action_counter =
                g->get_user_action_counter(); // make sure we refresh shortcut usage
        } else {
            add_quick_shortcut( qsl, event, back,
                                true ); // doesn't exist, add it to the shortcuts and refresh shortcut usage
            return true;
        }
    }
    return false;
}
bool add_best_key_for_action_to_quick_shortcuts( std::string action_str,
        const std::string &category, bool back )
{
    int best_key = choose_best_key_for_action( action_str, category );
    return add_key_to_quick_shortcuts( best_key, category, back );
}

bool add_best_key_for_action_to_quick_shortcuts( action_id action, const std::string &category,
        bool back )
{
    return add_best_key_for_action_to_quick_shortcuts( action_ident( action ), category, back );
}

void remove_action_from_quick_shortcuts( std::string action_str, const std::string &category )
{
    quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name( category )];
    const std::vector<input_event> &events = inp_mngr.get_input_for_action( action_str, category );
    for( const auto &event : events ) {
        qsl.remove( event );
    }
}

void remove_action_from_quick_shortcuts( action_id action, const std::string &category )
{
    remove_action_from_quick_shortcuts( action_ident( action ), category );
}

// Returns true if an expired action was removed
bool remove_expired_actions_from_quick_shortcuts( const std::string &category )
{
    int remove_turns = get_option<int>( "ANDROID_SHORTCUT_REMOVE_TURNS" );
    if( remove_turns <= 0 ) {
        return false;
    }

    // This should only ever be used on "DEFAULTMODE" category for gameplay shortcuts
    if( category != "DEFAULTMODE" ) {
        return false;
    }

    bool ret = false;
    quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name( category )];
    quick_shortcuts_t::iterator it = qsl.begin();
    while( it != qsl.end() ) {
        if( g->get_user_action_counter() - ( *it ).shortcut_last_used_action_counter > remove_turns ) {
            it = qsl.erase( it );
            ret = true;
        } else {
            ++it;
        }
    }
    return ret;
}

void remove_stale_inventory_quick_shortcuts()
{
    if( get_option<bool>( "ANDROID_INVENTORY_AUTOADD" ) ) {
        quick_shortcuts_t &qsl = quick_shortcuts_map["INVENTORY"];
        quick_shortcuts_t::iterator it = qsl.begin();
        bool in_inventory;
        int key;
        bool valid;
        while( it != qsl.end() ) {
            key = ( *it ).get_first_input();
            valid = inv_chars.valid( key );
            in_inventory = false;
            if( valid ) {
                in_inventory = g->u.inv_invlet_to_position( key ) != INT_MIN;
                if( !in_inventory ) {
                    // We couldn't find this item in the inventory, let's check worn items
                    for( const auto &item : g->u.worn ) {
                        if( item->invlet == key ) {
                            in_inventory = true;
                            break;
                        }
                    }
                }
                if( !in_inventory ) {
                    // We couldn't find it in worn items either, check weapon held
                    if( g->u.primary_weapon().invlet == key ) {
                        in_inventory = true;
                    }
                }
            }
            if( valid && !in_inventory ) {
                it = qsl.erase( it );
            } else {
                ++it;
            }
        }
    }
}

// Draw preview of terminal size when adjusting values
void draw_terminal_size_preview()
{
    bool preview_terminal_dirty = preview_terminal_width != get_option<int>( "TERMINAL_X" ) * fontwidth
                                  ||
                                  preview_terminal_height != get_option<int>( "TERMINAL_Y" ) * fontheight;
    if( preview_terminal_dirty ||
        ( preview_terminal_change_time > 0 && SDL_GetTicks() - preview_terminal_change_time < 1000 ) ) {
        if( preview_terminal_dirty ) {
            preview_terminal_width = get_option<int>( "TERMINAL_X" ) * fontwidth;
            preview_terminal_height = get_option<int>( "TERMINAL_Y" ) * fontheight;
            preview_terminal_change_time = SDL_GetTicks();
        }
        SetRenderDrawColor( renderer, 255, 255, 255, 255 );
        SDL_FRect previewrect = get_android_render_rect( preview_terminal_width, preview_terminal_height );
        SDL_RenderRect( renderer.get(), &previewrect );
        SetRenderDrawColor( renderer, 0, 0, 0, 255 );
    }
}

// Draw quick shortcuts on top of the game view
void draw_quick_shortcuts()
{

    if( !quick_shortcuts_enabled ||
        SDL_TextInputActive( ::window.get() ) ||
        ( get_option<bool>( "ANDROID_HIDE_HOLDS" ) && !is_quick_shortcut_touch && !is_hud_touch &&
          finger_down_time > 0 &&
          SDL_GetTicks() - finger_down_time >= static_cast<Uint64>(
              get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) ) { // player is swipe + holding in a direction
        return;
    }

    bool shortcut_right = get_option<std::string>( "ANDROID_SHORTCUT_POSITION" ) == "right";
    std::string &category = touch_input_context.get_category();
    bool is_default_mode = category == "DEFAULTMODE";
    quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name( category )];
    if( qsl.empty() || !touch_input_context.get_registered_manual_keys().empty() ) {
        if( category == "DEFAULTMODE" ) {
            const std::string default_gameplay_shortcuts =
                get_option<std::string>( "ANDROID_SHORTCUT_DEFAULTS" );
            for( const auto &c : default_gameplay_shortcuts ) {
                add_key_to_quick_shortcuts( c, category, true );
            }
        } else {
            // This is an empty quick-shortcuts list, let's pre-populate it as best we can from the input context

            // For manual key lists, force-clear them each time since there's no point allowing custom bindings anyway
            if( !touch_input_context.get_registered_manual_keys().empty() ) {
                qsl.clear();
            }

            // First process registered actions
            std::vector<std::string> &registered_actions = touch_input_context.get_registered_actions();
            for( std::vector<std::string>::iterator it = registered_actions.begin();
                 it != registered_actions.end(); ++it ) {
                std::string &action = *it;
                if( ignore_action_for_quick_shortcuts( action ) ) {
                    continue;
                }

                add_best_key_for_action_to_quick_shortcuts( action, category, !shortcut_right );
            }

            // Then process manual keys
            std::vector<input_context::manual_key> &registered_manual_keys =
                touch_input_context.get_registered_manual_keys();
            for( const auto &manual_key : registered_manual_keys ) {
                input_event event( manual_key.key, input_event_t::keyboard );
                add_quick_shortcut( qsl, event, !shortcut_right, true );
            }
        }
    }

    // Only reorder quick shortcuts for non-gameplay lists that are likely to have navigational menu stuff
    if( !is_default_mode ) {
        reorder_quick_shortcuts( qsl );
    }

    float border, width, height;
    get_quick_shortcut_dimensions( qsl, border, width, height );
    input_event *hovered_quick_shortcut = get_quick_shortcut_under_finger();
    SDL_FRect rect;
    bool hovered, show_hint;
    int i = 0;
    for( std::list<input_event>::iterator it = qsl.begin(); it != qsl.end(); ++it ) {
        if( ( i + 1 ) * width > WindowWidth * get_option<int>( "ANDROID_SHORTCUT_SCREEN_PERCENTAGE" ) *
            0.01f ) {
            continue;
        }
        input_event &event = *it;
        std::string text = event.text;
        int key = event.get_first_input();
        float default_text_scale = std::floor( 0.75f * ( height /
                                               font->height ) ); // default for single character strings
        float text_scale = default_text_scale;
        if( text.empty() || text == " " ) {
            text = inp_mngr.get_keyname( key, event.type );
            text_scale = std::min( text_scale, 0.75f * ( width / ( font->width * utf8_width( text ) ) ) );
        }
        hovered = is_quick_shortcut_touch && hovered_quick_shortcut == &event;
        show_hint = hovered &&
                    SDL_GetTicks() - finger_down_time > static_cast<uint32_t>
                    ( get_option<int>( "ANDROID_INITIAL_DELAY" ) );
        std::string hint_text;
        if( show_hint ) {
            if( touch_input_context.get_category() == "INVENTORY" && inv_chars.valid( key ) ) {
                // Special case for inventory items - show the inventory item name as help text
                hint_text = g->u.inv_find_item( g->u.inv_invlet_to_position( key ) ).display_name();
                if( hint_text == "none" ) {
                    // We couldn't find this item in the inventory, let's check worn items
                    for( const auto &item : g->u.worn ) {
                        if( item->invlet == key ) {
                            hint_text = item->display_name();
                            break;
                        }
                    }
                }
                if( hint_text == "none" ) {
                    // We couldn't find it in worn items either, must be weapon held
                    if( g->u.primary_weapon().invlet == key ) {
                        hint_text = g->u.primary_weapon().display_name();
                    }
                }
            } else {
                // All other screens - try and show the action name, either from registered actions or manually registered keys
                hint_text = touch_input_context.get_action_name( touch_input_context.input_to_action( event ) );
                if( hint_text == "ERROR" ) {
                    hint_text = touch_input_context.get_action_name_for_manual_key( key );
                }
            }
            if( hint_text == "ERROR" || hint_text == "none" || hint_text.empty() ) {
                show_hint = false;
            }
        }
        if( shortcut_right )
            rect = { WindowWidth - ( ( i + 1 ) * width + border ), ( WindowHeight - height ), ( width - border * 2 ), ( height ) };
        else
            rect = { ( i * width + border ), ( WindowHeight - height ), ( width - border * 2 ), ( height ) };
        if( hovered ) {
            SetRenderDrawColor( renderer, 0, 0, 0, 255 );
        } else {
            SetRenderDrawColor( renderer, 0, 0, 0,
                                get_option<int>( "ANDROID_SHORTCUT_OPACITY_BG" ) * 0.01f * 255.0f );
        }
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
        RenderFillRect( renderer, &rect );
        if( hovered ) {
            // draw a second button hovering above the first one
            if( shortcut_right )
                rect = { WindowWidth - ( ( i + 1 ) * width + border ), ( WindowHeight - height * 2.2f ), ( width - border * 2 ), ( height ) };
            else
                rect = { ( i * width + border ), ( WindowHeight - height * 2.2f ), ( width - border * 2 ), ( height ) };
            SetRenderDrawColor( renderer, 0, 0, 196, 255 );
            RenderFillRect( renderer, &rect );

            if( show_hint ) {
                // draw a backdrop for the hint text
                rect = { 0, ( ( WindowHeight - height ) * 0.5f ), static_cast<float>( WindowWidth ), ( height ) };
                SetRenderDrawColor( renderer, 0, 0, 0,
                                    get_option<int>( "ANDROID_SHORTCUT_OPACITY_BG" ) * 0.01f * 255.0f );
                RenderFillRect( renderer, &rect );
            }
        }
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
        SDL_SetRenderScale( renderer.get(), text_scale, text_scale );
        int text_x, text_y;
        if( shortcut_right ) {
            text_x = ( WindowWidth - ( i + 0.5f ) * width - ( font->width * utf8_width(
                           text ) ) * text_scale * 0.5f ) / text_scale;
        } else {
            text_x = ( ( i + 0.5f ) * width - ( font->width * utf8_width( text ) ) * text_scale * 0.5f ) /
                     text_scale;
        }
        // TODO use draw_string instead
        text_y = ( WindowHeight - ( height + font->height * text_scale ) * 0.5f ) / text_scale;
        font->OutputChar( renderer, geometry, text, point( text_x + 1, text_y + 1 ), 0,
                          get_option<int>( "ANDROID_SHORTCUT_OPACITY_SHADOW" ) * 0.01f );
        font->OutputChar( renderer, geometry, text, point( text_x, text_y ),
                          get_option<int>( "ANDROID_SHORTCUT_COLOR" ),
                          get_option<int>( "ANDROID_SHORTCUT_OPACITY_FG" ) * 0.01f );
        if( hovered ) {
            // draw a second button hovering above the first one
            font->OutputChar( renderer, geometry, text,
                              point( text_x, text_y - ( height * 1.2f / text_scale ) ),
                              get_option<int>( "ANDROID_SHORTCUT_COLOR" ) );
            if( show_hint ) {
                // draw hint text
                text_scale = default_text_scale;
                hint_text = text + " " + hint_text;
                hint_text = remove_color_tags( hint_text );
                const float safe_margin = 0.9f;
                int hint_length = utf8_width( hint_text );
                if( WindowWidth * safe_margin < font->width * text_scale * hint_length ) {
                    text_scale *= ( WindowWidth * safe_margin ) / ( font->width * text_scale *
                                  hint_length );    // scale to fit comfortably
                }
                SDL_SetRenderScale( renderer.get(), text_scale, text_scale );
                text_x = ( WindowWidth - ( ( font->width  * hint_length ) * text_scale ) ) * 0.5f / text_scale;
                text_y = ( WindowHeight - font->height * text_scale ) * 0.5f / text_scale;
                font->OutputChar( renderer, geometry, hint_text, point( text_x + 1, text_y + 1 ), 0,
                                  get_option<int>( "ANDROID_SHORTCUT_OPACITY_SHADOW" ) * 0.01f );
                font->OutputChar( renderer, geometry, hint_text, point( text_x, text_y ),
                                  get_option<int>( "ANDROID_SHORTCUT_COLOR" ),
                                  get_option<int>( "ANDROID_SHORTCUT_OPACITY_FG" ) * 0.01f );
            }
        }
        SDL_SetRenderScale( renderer.get(), 1.0f, 1.0f );
        i++;
        if( ( i + 1 ) * width > WindowWidth ) {
            break;
        }
    }
}

void draw_virtual_joystick()
{

    // Bail out if we don't need to draw the joystick
    if( !get_option<bool>( "ANDROID_SHOW_VIRTUAL_JOYSTICK" ) ||
        finger_down_time <= 0 ||
        SDL_GetTicks() - finger_down_time <= static_cast<uint32_t>
        ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ||
        is_quick_shortcut_touch ||
        is_hud_touch ||
        is_two_finger_touch ) {
        return;
    }

    SDL_SetTextureAlphaMod( touch_joystick.get(),
                            get_option<int>( "ANDROID_VIRTUAL_JOYSTICK_OPACITY" ) * 0.01f * 255.0f );

    float longest_window_edge = std::max( WindowWidth, WindowHeight );

    SDL_FRect dstrect;

    // Draw deadzone range
    dstrect.w = dstrect.h = ( get_option<float>( "ANDROID_DEADZONE_RANGE" ) ) * longest_window_edge * 2;
    dstrect.x = finger_down_x - dstrect.w / 2;
    dstrect.y = finger_down_y - dstrect.h / 2;
    RenderCopy( renderer, touch_joystick, nullptr, &dstrect );

    // Draw repeat delay range
    dstrect.w = dstrect.h = ( get_option<float>( "ANDROID_DEADZONE_RANGE" ) +
                              get_option<float>( "ANDROID_REPEAT_DELAY_RANGE" ) ) * longest_window_edge * 2;
    dstrect.x = finger_down_x - dstrect.w / 2;
    dstrect.y = finger_down_y - dstrect.h / 2;
    RenderCopy( renderer, touch_joystick, nullptr, &dstrect );

    // Draw current touch position (50% size of repeat delay range)
    dstrect.w = dstrect.h = dstrect.w / 2;
    dstrect.x = finger_down_x + ( finger_curr_x - finger_down_x ) / 2 - dstrect.w / 2;
    dstrect.y = finger_down_y + ( finger_curr_y - finger_down_y ) / 2 - dstrect.h / 2;
    RenderCopy( renderer, touch_joystick, nullptr, &dstrect );

}

float clmp( float value, float low, float high )
{
    return ( value < low ) ? low : ( ( value > high ) ? high : value );
}
float lerp( float t, float a, float b )
{
    return ( 1.0f - t ) * a + t * b;
}

void update_finger_repeat_delay()
{
    float delta_x = finger_curr_x - finger_down_x;
    float delta_y = finger_curr_y - finger_down_y;
    float dist = std::sqrt( delta_x * delta_x + delta_y * delta_y );
    float longest_window_edge = std::max( WindowWidth, WindowHeight );
    float t = clmp( ( dist - ( get_option<float>( "ANDROID_DEADZONE_RANGE" ) * longest_window_edge ) ) /
                    std::max( 0.01f, ( get_option<float>( "ANDROID_REPEAT_DELAY_RANGE" ) ) * longest_window_edge ),
                    0.0f, 1.0f );
    finger_repeat_delay = lerp( std::pow( t, get_option<float>( "ANDROID_SENSITIVITY_POWER" ) ),
                                static_cast<Uint64>( std::max( get_option<int>( "ANDROID_REPEAT_DELAY_MIN" ),
                                        get_option<int>( "ANDROID_REPEAT_DELAY_MAX" ) ) ),
                                static_cast<Uint64>( std::min( get_option<int>( "ANDROID_REPEAT_DELAY_MIN" ),
                                        get_option<int>( "ANDROID_REPEAT_DELAY_MAX" ) ) ) );
}

// TODO: Is there a better way to detect when string entry is allowed?
// ANY_INPUT seems close but is abused by code everywhere.
// Had a look through and think I've got all the cases but can't be 100% sure.
bool is_string_input( input_context &ctx )
{
    std::string &category = ctx.get_category();
    return category == "STRING_INPUT"
           || category == "HELP_KEYBINDINGS"
           || category == "NEW_CHAR_DESCRIPTION"
           || category == "WORLDGEN_CONFIRM_DIALOG";
}

int get_key_event_from_string( const std::string &str )
{
    if( !str.empty() ) {
        return str[0];
    }
    return -1;
}
// This function is triggered on finger up events, OR by a repeating timer for touch hold events.
void handle_finger_input( Uint64 ticks )
{

    float delta_x = finger_curr_x - finger_down_x;
    float delta_y = finger_curr_y - finger_down_y;
    float dist = std::sqrt( delta_x * delta_x + delta_y * delta_y ); // in pixel space
    bool handle_diagonals = touch_input_context.is_action_registered( "LEFTUP" );
    bool is_default_mode = touch_input_context.get_category() == "DEFAULTMODE";
    if( dist > ( get_option<float>( "ANDROID_DEADZONE_RANGE" ) * std::max( WindowWidth,
                 WindowHeight ) ) ) {
        if( !handle_diagonals ) {
            if( delta_x >= 0 && delta_y >= 0 ) {
                last_input = input_event( delta_x > delta_y ? KEY_RIGHT : KEY_DOWN, input_event_t::keyboard );
            } else if( delta_x < 0 && delta_y >= 0 ) {
                last_input = input_event( -delta_x > delta_y ? KEY_LEFT : KEY_DOWN, input_event_t::keyboard );
            } else if( delta_x >= 0 && delta_y < 0 ) {
                last_input = input_event( delta_x > -delta_y ? KEY_RIGHT : KEY_UP, input_event_t::keyboard );
            } else if( delta_x < 0 && delta_y < 0 ) {
                last_input = input_event( -delta_x > -delta_y ? KEY_LEFT : KEY_UP, input_event_t::keyboard );
            }
        } else {
            if( delta_x > 0 ) {
                if( std::abs( delta_y ) < delta_x * 0.5f ) {
                    // swipe right
                    last_input = input_event( KEY_RIGHT, input_event_t::keyboard );
                } else if( std::abs( delta_y ) < delta_x * 2.0f ) {
                    if( delta_y < 0 ) {
                        // swipe up-right
                        last_input = input_event( JOY_RIGHTUP, input_event_t::gamepad );
                    } else {
                        // swipe down-right
                        last_input = input_event( JOY_RIGHTDOWN, input_event_t::gamepad );
                    }
                } else {
                    if( delta_y < 0 ) {
                        // swipe up
                        last_input = input_event( KEY_UP, input_event_t::keyboard );
                    } else {
                        // swipe down
                        last_input = input_event( KEY_DOWN, input_event_t::keyboard );
                    }
                }
            } else {
                if( std::abs( delta_y ) < -delta_x * 0.5f ) {
                    // swipe left
                    last_input = input_event( KEY_LEFT, input_event_t::keyboard );
                } else if( std::abs( delta_y ) < -delta_x * 2.0f ) {
                    if( delta_y < 0 ) {
                        // swipe up-left
                        last_input = input_event( JOY_LEFTUP, input_event_t::gamepad );

                    } else {
                        // swipe down-left
                        last_input = input_event( JOY_LEFTDOWN, input_event_t::gamepad );
                    }
                } else {
                    if( delta_y < 0 ) {
                        // swipe up
                        last_input = input_event( KEY_UP, input_event_t::keyboard );
                    } else {
                        // swipe down
                        last_input = input_event( KEY_DOWN, input_event_t::keyboard );
                    }
                }
            }
        }
    } else {
        if( ticks - finger_down_time >= static_cast<uint32_t>
            ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
            // Single tap (repeat) - held, so always treat this as a tap
            // We only allow repeats for waiting, not confirming in menus as that's a bit silly
            if( is_default_mode ) {
                last_input = input_event( get_key_event_from_string( get_option<std::string>( "ANDROID_TAP_KEY" ) ),
                                          input_event_t::keyboard );
            }
        } else {
            if( last_tap_time > 0 &&
                ticks - last_tap_time < static_cast<Uint64>( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
                // Double tap
                last_input = input_event( is_default_mode ? KEY_ESCAPE : KEY_ESCAPE, input_event_t::keyboard );
                last_tap_time = 0;
            } else {
                // First tap detected, waiting to decide whether it's a single or a double tap input
                last_tap_time = ticks;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Upper-left "..." button with a vertical action menu.
//
// - A round button sits in the upper left corner during gameplay (DEFAULTMODE). Tap it and a
//   vertical list of actions opens to its right, each row an icon and a name.
// - Every row runs a real game action through the player's own keybinding for it
//   (choose_best_key_for_action), and the key shown on the right is that keybinding.
// - While the list is open it swallows all touches, so nothing reaches the game underneath.
//   Tap the button again, tap outside the list, or pick an action to close it.
// - The last row, "Customize...", opens settings: button size, button opacity, menu opacity,
//   enable/disable each action, and order. They are saved to action_bar.cfg in the app's
//   private storage.
// - The icons are built into this file (hud_icons_b64 below), so there is no image file to install.
// ---------------------------------------------------------------------------
void android_vibrate();

struct hud_def {
    action_id act;
    const char *label; // name shown in the menu
    int ic; // icon column in hud_icons.png
    int ir; // icon row
};

// default order of the list
static const hud_def hud_defs[] = {
    { ACTION_INVENTORY, "Inventory", 0, 0 },
    { ACTION_CRAFT, "Crafting", 1, 0 },
    { ACTION_MAP, "Map", 2, 0 },
    { ACTION_EXAMINE, "Examine", 3, 0 },
    { ACTION_AUTOATTACK, "Attack", 3, 1 },
    { ACTION_WIELD, "Wield", 0, 2 },
    { ACTION_PICKUP, "Pick Up", 1, 2 },
    { ACTION_PL_INFO, "Character", 1, 1 },
    { ACTION_PAUSE, "Wait", 0, 1 },
    { ACTION_LOOK, "Look Around", 2, 1 },
    { ACTION_CONTROL_VEHICLE, "Vehicle Controls", 4, 0 },
    { ACTION_FIRE, "Fire / Aim", 4, 1 },
    { ACTION_DROP, "Drop", 2, 2 },
    { ACTION_SLEEP, "Sleep", 3, 2 },
    { ACTION_WAIT, "Rest / Wait...", 0, 1 },
    { ACTION_SAVE, "Save & Quit", 4, 2 }
};
static const int hud_def_count = static_cast<int>( sizeof( hud_defs ) / sizeof( hud_defs[0] ) );
static const int hud_setting_rows = 4; // size, button opacity, menu opacity, reset

struct hud_entry {
    int def; // index into hud_defs
    bool enabled;
};

static std::vector<hud_entry> hud_entries; // the order here is the display order
static int hud_size_pct = 100;
static int hud_btn_opacity = 85;
static int hud_menu_opacity = 90;
static bool hud_loaded = false;

static bool hud_menu_target = false; // menu wants to be open
static float hud_anim = 0.0f; // 0 closed .. 1 open
static Uint64 hud_anim_ticks = 0;
static int hud_view = 0; // 0 = action list, 1 = settings
static float hud_scroll = 0.0f;
static bool hud_dragging = false;
static bool hud_down_in_list = false;
static bool hud_press_button = false; // the touch started on the round button
static float hud_down_y = 0.0f;
static float hud_last_y = 0.0f;

static void hud_set_defaults()
{
    hud_size_pct = 100;
    hud_btn_opacity = 85;
    hud_menu_opacity = 90;
    hud_entries.clear();
    for( int i = 0; i < hud_def_count; i++ ) {
        hud_entries.push_back( { i, true } );
    }
}

static std::string hud_config_path()
{
    std::string path;
    char *p = SDL_GetPrefPath( "CataclysmBN", "TouchHUD" );
    if( p ) {
        path = p;
        SDL_free( p );
        path += "action_bar.cfg";
    }
    return path;
}

static void hud_save()
{
    const std::string path = hud_config_path();
    if( path.empty() ) {
        return;
    }
    std::ofstream out( path.c_str(), std::ios::trunc );
    if( !out ) {
        return;
    }
    out << "version=2\n";
    out << "size=" << hud_size_pct << "\n";
    out << "button_opacity=" << hud_btn_opacity << "\n";
    out << "menu_opacity=" << hud_menu_opacity << "\n";
    for( const hud_entry &e : hud_entries ) {
        out << "action=" << action_ident( hud_defs[e.def].act ) << "," << ( e.enabled ? 1 : 0 ) << "\n";
    }
}

static void hud_load()
{
    hud_set_defaults();
    const std::string path = hud_config_path();
    if( path.empty() ) {
        return;
    }
    std::ifstream in( path.c_str() );
    if( !in ) {
        return; // first run: keep the defaults
    }
    std::vector<hud_entry> loaded;
    std::string line;
    while( std::getline( in, line ) ) {
        const size_t eq = line.find( '=' );
        if( eq == std::string::npos ) {
            continue;
        }
        const std::string key = line.substr( 0, eq );
        const std::string val = line.substr( eq + 1 );
        if( key == "size" ) {
            hud_size_pct = std::max( 70, std::min( 150, std::atoi( val.c_str() ) ) );
        } else if( key == "button_opacity" ) {
            hud_btn_opacity = std::max( 20, std::min( 100, std::atoi( val.c_str() ) ) );
        } else if( key == "menu_opacity" ) {
            hud_menu_opacity = std::max( 30, std::min( 100, std::atoi( val.c_str() ) ) );
        } else if( key == "action" ) {
            const size_t c1 = val.find( ',' );
            if( c1 == std::string::npos || c1 + 1 >= val.size() ) {
                continue;
            }
            const std::string ident = val.substr( 0, c1 );
            for( int i = 0; i < hud_def_count; i++ ) {
                if( action_ident( hud_defs[i].act ) != ident ) {
                    continue;
                }
                bool seen = false;
                for( const hud_entry &e : loaded ) {
                    seen = seen || e.def == i;
                }
                if( !seen ) {
                    loaded.push_back( { i, val[c1 + 1] == '1' } );
                }
                break;
            }
        }
    }
    if( loaded.empty() ) {
        return;
    }
    // actions that are not in the file yet (for example ones added in a newer version)
    for( int i = 0; i < hud_def_count; i++ ) {
        bool seen = false;
        for( const hud_entry &e : loaded ) {
            seen = seen || e.def == i;
        }
        if( !seen ) {
            loaded.push_back( { i, true } );
        }
    }
    hud_entries = loaded;
}

static void hud_ensure_loaded()
{
    if( !hud_loaded ) {
        hud_loaded = true;
        hud_load();
    }
}

// the icon sheet (a 5 x 4 grid of 96 px cells, PNG, base64) is embedded here
static const char hud_icons_b64[] =
    "iVBORw0KGgoAAAANSUhEUgAAAeAAAAGACAYAAAB1ILHPAADxMUlEQVR42uydd3xc1Zn3f885595pqjY2mBpCt0mA2A7BGCQlEBOS"
    "AEl2BAkpm+xi8pLyJrsp9NGEnk0WdrO7b4DdZFMgZCYUU01IIilgG7CdAlh0CNXgpjrl3nvOed4/7shIsuQmyZLs+/t8BhtrNHPL"
    "ued7nuc8BYgUKVKkSJEiRYoUKVKkSJEiRYoUKVKkSJEiRYoUKVKkSJEiRYoUKVKkSJEiRYoUKVKkSJEiRYoUKVKkrYqm6oEzDz52"
    "Cv/D0S2NFClSpEiRxoy2oBynZYYbVDqXliMtHNK58D05TstMJiOiCxcpUqRIkSILeCeU4YyYgw5qprwZ+rPrO79Q19UFAF2oe1cd"
    "lueLvfnmwe/LcEZ05Dto6L9HihQpUqSpapDx8NwimnIe0EkJ4EwmI+a0vAPe657+UnXZKbzfGj6Bid5HgvaH5UOZGcyAUAJs7Vuw"
    "eI1csVIouVrCf/zSA/NvhPcL1JxPiwjEkSJFijR1QJvO58W6GTMIABobGy0AZIns8O/PiAxa0NbWJgBg5vr1nE+n7WQG86QDcI7T"
    "sh+8mReajxZSfh2Mj0hH7C9dAWsYVjOMbwCi/hsF4QhIJSAUwRpGUAx6SIo2CP6PzEG3PbT5s5G30V5xpEiRtj73D7aywqmGonlj"
    "/K0v0dDYKGauX8/55uZhDaYPLF+eUFUmLs0GBupg+gpUShTt6nnN3SPcTNHQ1iYaG9tslrI2AvCw1wjUggxlKWsvfTp9hJNwvsuG"
    "z42llOsXNbRvLEAWABGFzB14EqEtTAyAAZCQJN2UgtUMNvxQYMx1Vxz6698DoWt6st2IaMID5fMQ6RkNhLZ22wIgm4Xdgy4ApfMQ"
    "62aAGttgs1my0fHuqjmfxZw5oBlrQOs78tycT9vhYMsZFm0I5502wGaz4AjKYzGWQGnkxGykeaB1+7FVq5I9onMOk51DTIdYz38/"
    "QA7DHiqkrGJrN6+OmNkAWENCGEj5BAX+Kyzkn5NJ8eRvjz5t06BxC4g8MCks40kB4IFAbHnpnK8JIa5w4rK21O2DGRqAJBp8rMyD"
    "rdihP68Q2QJM8WpXWM2wln+04e1Nl/7oA0t7BlrakSbimQMhA2pDg2ic087UDDPse8JBuvtNctsAWDqXkyNZANHxjo2Fm89DpJth"
    "aRiItl7Pm2NM9tq7jta25nua81ueXy7Hcs0a8FRegEwkf9KcE3l657o2PHr//nDEqRb4OIydCykOlPE4IAisw7exH2AzfAcAQLgO"
    "QABJBYBh/QC27G8kKf4CoqVE4r4/zv3w05vHLLOcaBBPOIAzGYhsFvbbT59RXZVI3RBPOV8qdvqw1moieifiuR+oBAazkEqIgUdv"
    "A37n54AgvGMhM8MQAanpcVnq8VfqLu/cK993x/ORJbzr73XLnApUhwD3jbtnJalYPccyTlKKPuEFeOKgzzz7lYqng2mqbxtsA2Af"
    "znVNk1oeS8YsFE78FKMLFz3w2enL0jmW+WYy0fGOLXibBxzj0h/wAUGg5wF2rjF6PkD1BDrUsgXAkELCsHlLklorFT0hCH9l4scT"
    "fbHnmrKkIxCPDryzczl3r0PqTmOr/4EZTSqVrAYzjOeB/WDAvE79C3IaLhCLN1vPzABATIKUFCLugqSC7isYCPmYlPS/5XLp7sdO"
    "OPNtAGhobVXtjY1mIkBME/swhN9/0ZOfqUtU2aWxKvf9hU3lACDVb9FWLF3b71IWgqA9g6BsugG2/Z8hHVHnJh0AQFDS0L41ABMR"
    "bQaxtazjVY6ymjeVe+2iq99726oIwuN8f/MQbWsaqCnbbjDAkuXWBrWx883DAi0+YJk/Zi3mCUEHJmMCgWYkYoRNfebmgz793GLO"
    "QSINO6UgvJ0Ag7EnE/gkgI6VscQ0IR0IFyh1dZ2y9HP1v99lQJtqx7sTyuVY9oN3yVW9eyuZOMOy/ntr+diEG09KCRgDWAYC7Q/6"
    "XSkdSEGQIhzEJa+khXCeI7Z5Y/m2My6JP9P/HSNZ1ZGADLPodzPPzuXcvd5V9VmW4psyFjuamWFLZVhjDED9Xk0xynHNIZiZCaRk"
    "Ig5yFEyp/DZAP3b88v/7QwXEE+HFmVAA5zgtm0XeXP7M2b9JTY9/qndD2RcEd6DlKh0h3ZSC3xf0ANTG1rRa8J+FVWs8n0xtbfje"
    "cjk4jFw1h5hOYranOgm1vw0s/JIxRJCDIFztKF02L5d9Z/41R/1iU8WDET0wYwDcfB5ixowGamxrtzRkD/eN3OwDydh5hu3HSdDx"
    "1vLhVUkhmQHPZ3gBM4ENg4iI7bRq5XQWpgiEdxZgjgM2FsYvwZrAwkLLREpa3zv1/s9Wt44b0Kba8Y7S6g2fceIlV/XurUT8/zD4"
    "y3HX2VsbwAvKYGsME5g4nPmZWQzxcDIYzOGfRCSkq2JwHYGS53lEuNWzwb9+6pLqp4Bwv5gia3iQGlpbVXtTk557441Oat5Bn2Pg"
    "mzIeP9r6PkzZC6ELFmGUz3gNBWYALJSSsioJUyy9DdCPdbnvv1ac+Kl1GWaRBXhXWcNqQuFLeXNpR3MmOS32qb4NpUAQDYJvosaR"
    "gWfW+cXgv9jK/8kefsvrW/nIxyuvn2aeO7cmKJpPkcQ/JWrdo0s9vg0fGpAQpMq9gU7WxQ622r+tBZlFHeggINoP3uHRPHQfl2AA"
    "GKAdAPD6z46crl17LDFOk0QNOtBzUgmRFELA8xnaAN19xlQmRyKCAEiFTx/JjT1aT69R573yq8NBzSGEmScJhIcCjMjmEbrV24cD"
    "mEfHylhsmki8AzDtFSyVYSu+NUFEgokVgcR4HG+mBdQxBzR7DXjSH+8YWr1E4YLg3qv8r5HEpTFHzSx5PnqLfQZERKG5JWmASTIM"
    "Ayj0ffa/x7KvS+wFzEQyloonvkiazr3vWu/GQmfhMspS90CLe882ezMi0wJkqUkvXHHv8SLm/ptIxI63ZQ9BT6+pPP5yF9iE4SwD"
    "gLXmoLvHCKn2llXJDBHOW7j6wX/OEt22K61hmpi5KyMIWb70mfThTlw9aTULa1hsdjsDOlHjKr+oc+zzN7NH3fZm6L7ICLS1iY71"
    "MzmXzg9aXTbn02L2jHU0p3Em9wdXpXNpd/Zx4mLlykzgG8smhHBlKaRT0+Kqr7P8hSuPyP08Csra3mcJ297HJW5gFqcZy8cmXDHd"
    "VYRAM8q+hbEwRMwMEpX5jLaxZNXTa5Sa7Jbw9lqMxO8AbLhZnpmtilcJ45c/OBYWJTNTC0BDcycn6/GOh8v59iv7ZsWE89N4zF1U"
    "8nxoG2gwJI2ZpcXMzJZIyOpkEp6vnyt6wZf+LpNctqdDeCDIFj5+f4akuFQopXSxpFFZxO3U2p95WLzu1K0DjHAdJWMuTNm/rdxZ"
    "/OrKUz+5Mc0s8zS+925CLOA8OggES0+Li52Eckpdvh6w52tS9TFV6vVuzh7668UheBtUC9oNhXu1dviVwwB4MijT1iBbGvMBEVou"
    "f/acN2Ip5yavGFjYcC3LIOGXNAvQxZnWL+TS+F+PmShyRW/pVh64j5vNwmb7fzZ0H7cQ7uNWxSS0ZZR9oOhZWyqzrZSpEeF2AG33"
    "yo+I1KSzhJnpQz/vmeY64pgdtRhBEDSuh8bUnIeYPQOERlgKwcsf+ln3dFHsPJJi7gnKSXwYvpgr3Yk/3vFSa4ZVUzPp32R7ToxJ"
    "N+86zqzeUqEfvGpbA7DiqhxkOm3DsJIAc0+hYGJu/PBk3Gm7+6rSV89ophv31H3hhtZWlW9q0ie13z6Lk6mfqqrkIt3dA+1rQ0Rq"
    "+6cg2DAaiAhgIiEESbnFu6wxlYhm5nDDYTvc2eGNVewHHPiBdWprzokTzV24fMkX80TL5q660Vk97/xgtwFwhiGaKW8yz6cPFVKc"
    "Xe7xGZU9WmvZJmpcWezx//d7h/16cY7Tcg1mc5ayOrtjdj1n0a6zDLqRFzvn0003X/50s3BSzo/9YmAJRIIggqIxiXr3iDKVPkVE"
    "t2S4QQHtOsLuwPEJHuhWHriP+8bbbx1vLR1elSTJTJv3cf1A91dJEUQQqKxyaaePYZJAmJlAxGf+b1etL2m14yYPIiHAdtIBd/Ni"
    "NLOcp/X0FN7/Qpf4+cttd9214en21XPOve49VfsdNs3v69RU3hxeOqWBuwV8s6TvuKLvvIQb/y9jrSqU+gyRGBG8HG4UWyYwAUJJ"
    "Z5BlZsI0C4vKzzGs252ICMrzS5ZIyKpE8sdLriwed2YzfZkzLLiFQbRnQLh/v/eEZXfPp2R8iXCcWUFXtyZAvuNu3gZ0mUFEUiXi"
    "khwHbE3oHu0rWDB39wfghnMAx1UqmQAAchRYa9iSB2usqSBh6zAOQSyD7m4t4/HDKJlsW7jingsemffxmytWfBgSP/Ut4AYBtFvL"
    "4u/iKSdW7PQ0ERQzWLmCgpLe6HWbb4SFOfKcpVEUYyDw+bgpyHBGZSl742XPNJ8Tr3Yby71BGJhFABtmNvTZTCbzq9C6bo+o2/8U"
    "ZCBeOfTIvcH2KJI4XQo6eXv3ccd+ITB5LGHtEsHwNO0XLbQ2XEl7myzARaCP1dAnk6WTbFA+tqoqMc0pCRTWv/bWW4/e+cLsT1+5"
    "gY3ZG6FbecoDd9D1ybGkZtL5lp7zquKpm0p+ia21lkiMMOmzZWZWMibjriOJgMAAnl/sCeeDcGhJ4dTFY64kAH5g4QXF0KIdBiZE"
    "QjAz9xYLpq4qdf6SKwuCLqXFPIflwHu127qdOSfz1KRPXL6kWcZjPwZRve7t1URCbXt4syUiqZIJSVJC9xWM8fzVpM0K+MFfVHXi"
    "VSL5FgK7lmoBdG/2SVdbXx9qjV8rfDXXavMBInq/U52qBgBTLMEaY0baShlw75Qp+4akUCIRv2nh4/fvm3//6dlMJiOyLS1jXm96"
    "AgDcaIF2kMUHrbY8wDAysZSrCl3lH103L98d5waVpbGxRuegg5lBlz+D77GxJwPcH04hgrImEjx/00deqPoR3dITLroiNzQzBPIg"
    "BPY/ZtapTxY9C2uBss/oLdpB+7jbsaLd7SBMQEAgwQMCO8ZDs2eA0jmW2wVcppOMXz7WicenJV0FqwHtaXh+WbN2pHTiClLGAVKV"
    "SWi3Gue5EL4ml+0+IenGbywHZWvZYvh9RmZm2JibkDFHoFgubyj7Zpm1ts2UzKqSqV7jcKdFXMhkvJZ9UzxMBHIOsz6JwSek4lVH"
    "MoCiV7BgpqHrmMqYkF19haC+OnXenVcWOqiZbui3zndrtzM16QWP3HWeU1NzkymVYcu+JbF1+DKzISGkU10lTalsOAh+D2NugxN7"
    "7JH3ndKxHV/dCeDVyt/vBMKiHtYrv58ZZ4LoE05NdbUplWC11sSQI4GYCBLGsClbG5te33Lio/ful/3AxxY3NDaq9vDZG7PnRu3i"
    "SZ2IsjbzVLqKiQ/Xnu4vHWlIAIGnPUm8pBJstUXP351VC/K8BhnqS3U8iqJ+VbniQO2zJgJZzaziqmraXuZwAKuADAHZaB+4BaAs"
    "zEu/oIu7CuZD1nBCWwhmyB3dx90dIczjkSvBzKhUeFMKMp3LyWzT4Ml6W8ANPA2/VLJ+GTYsWACBzat+CxizW47tTIZFuhl2yVW9"
    "ewty7mIwjNEgEmLLe8eWIERNKiFLXrmjUHB+sPTfe/L/tX7vPgAQDmB8doH6YIDLeHOWxf3/xjFT9hZpQ19NuKlTtQkQaM8MZ2UT"
    "QXUVijrhJq6/Pdu7pilDD+2ugVmb3c5/vOvv3Pq6m3ShoNlYQWLkQCtmtgSQU1MtTansm5L3Syb7bw/PPf2JgZexobVVAv0NFtYw"
    "0DJ4HLe0UHrOHEIaWNc2g9ob22w7nf46gNcB3NHw6P2X2FL5H0D0f5zamr11bwFsjBnReKi4pL2NnX5sWv15C5bdXWg/semb/ec4"
    "hS1gwCvEY06dt5+TUEI4LIgIKkYobvKYyH2pUhjDZsdyvkQWAEqXP3P22qoZiXcVu3xBoQsa8WpX9XWVpgGVALFIoCws5yCp+dln"
    "X/zF4RdPr5H/2dlrNNHEV08bDsKVm0xTuWwlSUVglhaEDb2m87Hzms1F9/fMcFOJ92wvcJk3R5aKCgBCsO/mmtMBIpC9yxZ/EUvE"
    "Zlb2fOVwllbMTUiwMYWC13LGZYkrmVl+/NKZTf8e6PcSyX0hUANAA7ClEv/w2mvxSmMjBNrasH5OI5/eTB6AuwHcfc9V3jlC0A9T"
    "iap9h/9OImYW2gTsOs4vbv+X3vd+Mo31mQyL3alqVqXAhv5A+x3vd6qSN5lS2bKxW41yZmYt4zFVqXr1E22D61e8/+NPVX5IDW1t"
    "sr2xzYKydkvobUEHzm/5BZRGXiAP5D9w+usAssevWPLjGOHLJMU3ZTJRq3v79NYCwghwvM5O7VSlvrFwxT0d7Sc03TyW0dFq106c"
    "4eQYK77ajbq9PxQUdczX1hOWC0HgGBIQYOCaVz5TX7YOe73BmEz2sWqH4yKgLh1YCsSXSj1+Uhd9a5lSgpAoAwCVVwFAGvkoeb7/"
    "fjXDhBbvc//18i2HfbImKT/UXbBGCMgJP7aBEL71MOrUiW/gc0+UKpsLUxA4BBN4ZTDr2rhMHPGu2Dc+3FbciyGOFzFVv0PA3cO0"
    "Od3oit6vVKcSp/YUC8PuNzKzScZTUtvgxe63iud8+vraP/GlvNhqnCAUqqUjTQW8GkACgI3H0ZfNkm1pYaampsq4YsrlINJrwHQJ"
    "3Xb7lX3tzPzTqkTVokKpYIbuCxNIBIFvqlNVeweF4D+IqDmXZrHb3IBMRmQBPn7Fkr0dx70HRPXWD+w2LF/t1NYoUyw9DxN87eHj"
    "P/4gUNk/xhoGkW0P78NoJgnuz3XfDPQTmt4GkF342H2/Yvj/7tTVLNLdvRaWCWLYp4fIsjTlslVVqZtOfHjJ3/JED41VnvCEWMAd"
    "62dyvin3x/7/v+LlsxuttR+0JN5rjT6u7KPaGg03Nkbmr69RIkLMCk0OVhmfnxMx9TCqxEPZvW7peWdQRPu/W6gFzAx69TY+3wvs"
    "nx1FKW2YJ4MlDJDs7DXGdeQ/7qW8HxDhWWaIqdZuMsylTYqX7/nP//fGw79+9B/+9c4r95l18GfLBUD7EXC3ce0IgL3jap6uuHxF"
    "yfMtOAywHCjL1iZjKRlob3Xrr55p+MFfj9nHavyXUNhLKBQAdIVOFMjKtXUAvAxgE4f5iQPGFHFzJQe+NcOq6VJaC+C0JVcXb0ol"
    "U+f1lQqahgQikhCyr1g0VYmq9J3XlBo/cRG17S6u6HRLC+UBdoT8hYzHZwa9vXrEPV9mBhE7tTXKlEq5cmfxgpWnfnJjWI+5zQ5s"
    "zDDGK3ZuB/RmEB/f9ByA00587L4WGYtlWGtYre2wFjsRsbVsPJ9F3P3F8SuWHJP/wBnrkMkIZEdXxniX7wFXWg6aS589+6hYQpyn"
    "fT5Hxp1ZjiJYzQjKGmwYYRbAGM+jkuAk5EekEh8B4/+Wu/1C9pVPL7HG/iz77l//lggc1YYeMvaysNwCedCnX3jxxZ8fftH0WvEf"
    "nb1GYwKrqA1wD9lETMhC2ax817nPP1dZQE3Re0cI+jqLPX/7a7c2rMtFGK9YtGFd9Ai4IyoPQc1k7ryi92upVFV9aP0Ohh+ztXE3"
    "TtoGf6vA9xhr8U9CoVQBLwFIAnABlBDG1jKAN4nIVMpSDjsZNWVJ97czPLOZFi+5qjitOpH6VG+hz5AY6o5mMMAcmAyAtvSaqb/Y"
    "D4OuSC945O6Ms1fdqX5n98jRzswMIVjGY0IXCv/0yPzTr99s9VLTrglM2wzijMigBVmilpOW3bMCMedXMharN+WyJbFl3AARCRsE"
    "xqmu2tvpM78A0YfTzCKfHd1G6S5zg2Q4I4jAWcrazAvnXOq4YoUTd75JRLNKXZ4tbPJ0uds32jfWamYTWDYBj/HLstcbmEKnpwud"
    "nmGLlBNTn5FCPph96TM/ufCxs6ZnKWvDfOBI7wy+0BV9yOef+8/OPv37mqRQ1k58OgWD2XUIRPRHIjDaGuSUvs7KkZBSUchZCYxl"
    "tabd1Ppthr0l07OXJPXVYtlj8ODtEWZmKRQT2L79euGsH/z1mBnW4J+FQB8Av2LpVgN4BcBPAGQAfBfAVwHcXJl8t7qoy2bJrlkD"
    "5gyLPuGfV/K8F2OxuGRmO+RBkkWvwMl4ovHOa0qNlCWby/GUHbMZZhHm+t5/nErFLwl6+kxl3I4M32RCmGJp8SPzT78+zSzBTONm"
    "9W7dsrBZIjt31Srn4RM//qD2/EUAOmU8Lra4b+9AWAZ9fdqprTn1xGV3fSVPZNK53Kjun9g1Nyq0Ki98+KP1LS+fszRR415hNdf2"
    "bSprE1gmQYIABYIkkACFJSPH4xXawVBEkGyYS12+DsraxqrUF1P7JFdc+GTz/Cy16wjCQ1RxRQvB53uB7XUU0dCezLt+YUCi5LG1"
    "VIm/WN8+pS0Kssy7a5TyeKitBZJAnHKdTyQT8enaBHaYBYtNJeKyt1huOe/H0/5qLS4UEkWEe4OqYv3+BMClRHQ/Eb1ERIXKq7y9"
    "x5LNks3PAZ17UV2nDoLzCWRHWDtZKQVgzOKKBT9lhysAnHb//TEpzf+QkA5bO1I5SGYpjIzHhOkrLH7khI/fPHfVKidPZDDBhUlW"
    "z5sXzF11o7PixDNWBqXyIgCbhKMI1g57XMSQQV/Bynjimg8sX3JoPp22mUxmpzk67gDuh++lT559VOqgut/HEs6iwqZyYA2zoHfa"
    "Dk7QECIiKCIShU3lgAQdlqxRD166pvmsLLXrHKdlNM31LxhhAYiDPv3CiyUPF1UnhcAEFhVgwMZdEmXfvFBUzp+ZQUNrU0favdUI"
    "2Fw6J2HNP2pjecuphG3MiYm+UvG55mzNlSbgLwmB6QDKA+B7FREtBWCZWTIzDXztyPE0N5NpzbD6RKb696Vy6ZepRFIwWzNk4MpS"
    "2WNJ8uO3Ztbv25wns6PfMxmUrrQV7K0z5zi1tcfpYkGPZP0ys3Grq5Uulb7ZD9/V8+YFk+VcVs87P2hobVUrTjxjpe7p+xiEtFDK"
    "Dps9QERstJXJRLViugxE3DFnzk7fv3EFcLjnm+ULO86arlL0a+WK44qdXkBEzuQI4hl0XR2vTxtY1LspdevFT6Xf30x5k+GMiKa6"
    "/ms0iVzRzDbmCBDx8qObO3wgHd2nPUjMTJQli2M+uo8Qao4X+MRD5jNm5nhMkefzNczs2ACnVn6kEEY5/5KInmVmRURMRKby5+bX"
    "Di8KWmCZmUB8re8HmkgOaWtIZFjbeCxeVeVWvx8A8nlMtbFLs9HCp91/f4wEXWTKZR4u37ofvk5tjQq6u29f9oGP31CB76QrRNLe"
    "1KTnrlrlLG/85ApbLn3Lqa6STMPPbQSSQU+vpXjs7AWPPHBEPp22Gd65qPZxvfF5pEULMuSK2G2xlPOeYqcXkCRn0o4qARmUjQE4"
    "EUvIezJPpfcJrXhEk3u/JokrmkHCGAaIfoPKLBZpz1E/tGKE4+NuLMVszED3c1he0pV9xfI65Zl7ALBw8AMAyyqW78sAflcJsBqz"
    "RSQRWbSAPnlZ9TNe4LcnYnEC89DPZ0GAsbYJAGaswZSygEPrN2t768w5qqbqCFP27HAsYWYr4zFpisUXEdB5mUxGrJ47V2OSpgmu"
    "njcvaGhtVcsWnHmD39PzG6e6WvGW9w4AiK1lmYjHBPkXg4g78vmduofjBpb+9n72mY4Lk9NjpxQ7vYAEOZM97o8EpF+22kk6M62k"
    "n4UR0Zloxuu/PpPAFc0MjjkkekvmzVRShOlsaUSR63uQ+qFlGfOlBHjIpE6AjbsujNHLPnlt7UYQLBGtJqIbAHwbwA/7O0WNdYOE"
    "trDyGJOkJUoSeEhaHDEobFdi35fJsGjElBq7lAPsB5bnEiToIusFm+v6bkkXwSCy2gvOf+Skj3V2zJlDmOTNKNrb2iyYyWrvK6ZU"
    "eku4LmGY+0NEQvf2WYrHzz55xb1H5ZubDXbCCh4XAGcYohl5m3nx7MNVXH233O3b8SjQP14SBFXq8XW8xv3w5c+cfXaWsjbaDx44"
    "+CbcFW0TLgGElTPOeraXc5BR/vaepc3QsvZYY0KoDVqkUaV5HUQ7wNSWgWBmwcyCiNYT0brKRDrm46axpXJswlle9o0GBhfmYEBo"
    "EwBMhx+Q3JCiLNmpsg+czuUEEbHi1IdUVeoIUy5bDJM7y8zGqa6StlD65YoTz/h9Q2ur2hUN7ketbNY2tLXJFSd+ap0p+xfJREzw"
    "8JXkiNlalUzEDPM/AkBDW9vkADDQIEBgq/HlWJVbowO2k23Pd9tmFoiZwYzvZDIZsQazowl+oCbSFc39lZjFktAcaohSdfbA8dea"
    "YQWivQxb8JZWmAi0ZRCtBojXzwETkSUKYTfOwGMA6Ev2PB8EXqcjHBo6iVtrWAiRrGFZDwAtLVNjfpydTnO4wDFf5rAk+rDnT0KQ"
    "KZU9y/ZqMFNjY+NYW/kE5ndeY2kFNzWZDLOo6XF+pXv6npXxuMAwqUnEkLpQZAh8esEjj1S3NzXpHT2WMQcwMyhL7frbT3+pmsDn"
    "eL0eE20ZHceWeTK9hqKDCNIrBNZJymPsZ56dH1nBQ67PBLmimcFKCdlTMN1wyg+EJkd7FP28B6m/MtUL6K4h0GFa63BCfufnrIQj"
    "/MDr1kI/CwDpAVsUOxtgtf0eImLOsHhh0/Q+Jn7acRwQBn0/GTYcc+NVjkkcBgBz5kwBADNTlsg2PHbvPkLJk02xFDa93/L+WFWV"
    "Esb3blu+8Kxn0/m8yNIY1L1mUJpzMs05Gf4fbX6lcznZ0NqqxgjG3AHQ0tNP99jyNcJ1iIfbtyYiGwTspFKzmLpOBoB0Pr9DTB1z"
    "t3AeaQHkTUwWGmIpd1a5x9+yJigBbsqZVCUGAs+A9ZB1NJN14koFJS8N4LE1WBdZWoMXKf21ov/z5VsO+8QuqhVtEzGSPUX753c3"
    "v/JWWJox2v/dE5WMg6FHvvfMzIWUmbB0l2yW7J1X9umtLCYHgXmyq6GtTbYD2rf2I7Gamuqgp3fYbkJEJEy5rA3EdQCo32oejdK5"
    "nMxTs8kjdGOnOSfX/e2waqALnox5+QMXlAa9d5Tu7nzFU/KRBx64rU/0XSbjsUOs528ZbEawEEJIiTSA+5BO79D3jDmA+yFFjNOE"
    "FEC48hH91otQRLpsvLYf/fXnXp9fJmbBE7gxT0REAv4Jf39kuv7Aqv39QsBUKcrNYKF9AwJ/cPGqxU4LbtRZRAwe6gocWCvaVZQM"
    "xrVWNLOSBIS5m0BbgwDaIwDvsavArW976C6a0AwGtlv3MrKYOrELM9evZwCQoDPD1QMNY6TCqGRS6r6+Pz52wsefyVSs5lGBv7VV"
    "5Zua9Oxczp1+aPVHYHHmW6vpeNi1s5gZDpV6T1q1dJWQ4l6f+L78sYvWZTIZkW1p4VEEfXFjW5tqP/10b+Hye38hYrEW43mWMHg8"
    "EUOasgcwn3rqgw+m8kQFMG93sNk4BEY1WqAdxJhtjR3kGqpYTWBj7fIbn+nQvu5DmLzNE/oIA+W5zYeeLhSBgc1RfQQi4xswcHBC"
    "eiki6ooaNgy5eENqRe9VK/5j0zjWihZEsq9kPRbiznC4RfDdU+W4ICpia2mNrMATOj4EjbwtQwQIC2dKXGxmyhOZhtZclQbmGs8H"
    "MYstIMwMoSQA+jmIuC3s42tH873tRPqkx+5ZBOX+ULjOHCKC9YNKXwcCBNWLWOxAEvRJp+yvW7jy/iuz80//EbJZ7AgMh6q9sm8t"
    "iG81xdLFhGFSaInI+j6LWGzvQl1wFIBVGYCy28k0Nbb3CETI8rcfOaMahEO0b7YAcD/yph1Ulex6s4+FgLR24oAmlCA2VgoBOcw+"
    "MFnN7MRlqgalwwCsBDIEZCMAD75Om13Rf7vl8DNrUuLU7r5xcEUzTCIhZKFsnvr5c8+/MLWbL0Qa3VzDlP/X10rA9NeklLO1Dbh/"
    "riEi0laz67g19YoPBvDnys94Vx0bCHxj5o0kCIdqrQEavEcthKAgCErGBK8DwJpJ3pihHyq+W3WYiqlZ1vN4uDrlRCR0seSRFCuA"
    "SlrPTiqdy8k8YBc+em+G3FgLCNC9BQMCE5MIbSUARKx9zSBmIdVMpyr17yetXrqwrIsXrAQ27TSEK27oOWvyr0zrxUsiHj/SDhf1"
    "TTAqHlPslRcAWNUWRkNv13mPvXuGwLou5jBzHYflNIf1U3S92VfyC7pY7tUlv6CLE/Uqd/slr08X2cIM5zRlZpZKOpZQCwB5dEQ+"
    "6OFUcUUbCj5XKNuNiZiQzGMLRwazqwgEastmYad684VIO7vgI0YLqPmfDywxeK0UEjQ0jJLZxhylSIv3AqC2ll1XTKclXLvzjNj0"
    "/ZVwZwUmYAxxXQqSFGi/XKj13wCAlpbJDeAKVCCkOU7G3GGtWma2MhEnDoInH7n/8ReYmXa2XV9/2tKJy+/OxGbu1WI8z5hS2RKR"
    "JJACQWyu8A8ICvsIKNaa/c6ewKmtaY6xexuw44FRA9XY1iY7jm72AV4qYy54hAV/Jch9LgDMbGzc7ns5Lm7CmHWYyOhhLCViwxCO"
    "iP2fe0/7ClsYxgR3bw1bz9iqvWIHBkWN4VZ1zAwlSEdT31YuYxaW50Ae8pmX3379V4f+vavoNi9AomJ1jMmiZXdrvhBpFKpEDVvg"
    "WSn4Q0wYHP5amVUYphHAzxrn7LpZprEFIgtYGH1CPJlye4v+0GAlVlKRtfpvxfj00pb9hifxc27pcBJi+FmbYIXrClsqrUA2axsb"
    "GxWAHZ4307mczDc16YXL7z1FJmOXe+s2BsSssD1hu0REBMdbv9F362tPWbjinsvzzc3ZnQ3M6t/3ZoiH2dpvgDFMdAsRGwMQHQpm"
    "mr0DnpZxLI4xfIEUZkAoIWYcVnvIZAqDDkoaVjNGCh6y4Mjy3dYqeU0DAe24py322onHGW+vaZws+4AYgyvHYfENUfLMc0W30nyB"
    "ouYLe+5YC59TSXIlQBg6MRIgvMCAIRbmfsgJpFEezX7gjmh9x+YJ+MOVfUoeCiqlhCgHeOL88ylYXM8SmNxjubGx0baHx36c1RrD"
    "d6YOQcTglaNhfC6dticsX55g2vifHBa82OG2nAQ4QXevFTH3kpNX3JvLn/CxpxHuWe+QRT57zZrQjSvoKVMul0iIOKzlgYsBYhbW"
    "98HAYQ1/aavNHtfUtb1jbWKqUzHg9QW2EoY/4RFYHPowRBTgvPNqzTSopmy7vv3COfPjDn77+lpZpxzLVUlQuDgc7ZhhG3OkKPtm"
    "+dHNHT5zWgL5CMB7KoBbYJEFjKDlZc/3iYQzeCYhEeiySSVShxY8rwkUeyCXg2geZ9BVCnzYW6/u3VtBnlHyfDCzHMSPzVW7RNvA"
    "xcTUEKutnDyxtbAQrw+0Hnfg4lF6Td5pbGuzlCh80KmqOjzo7Rs21Wl7LGFma2Sy2gmCnn9AJvOdxatXy5t2MCAs29LCyGYRl+7b"
    "paDsC6USPFyrQgYIpByjd+icJyxEn4iEECRIhH9O1Kv/+yP4jg18Ey4/SIS6Yonta29IGiFbYSfWbFHzhUgDJkYiy2DS3gt/C0zw"
    "iqtc2qJaEVf25rT+ZwJxehccV1sLJBFx3PCXk/F4lbGBGWq9EQlR9nzNgpZvXkxMauYyZQFe8Mhd1SA6lP0Aw7k3KYwILguIt4F3"
    "qmZtFbibC2hkBIg4f3Sz397UpIXlvwuLbOy8fUYgYcplgPljyGbtTfPmBWCmhtZWleacxHb28WVm6vNTPhHeJCWxhWVLRKw1i5hb"
    "VfBKhwNh0Nr2fHbUdD7SmMKXQfWeb63jkOgtEF5fK3DQfhaB3nkQD2y+UFUVNV+IVIFdBrI5e7S/5IrCra4jM56GpYFGBZEseSWT"
    "TCQ/mP9ebzM1U45zLKmZxsUK5gwLypK+44rSITFHfrPkeXZo8BWYTSIeF8Vy6eG/6tQLnGFBY1ElavwtJrbLlzqCgzq2tj+9ZzCl"
    "lCIbBEU29jUA2CIVh5nS+bxYN2MGtTe2WRDZ/ACPxAeWL52mpH8cWCwE6Myw0hbkKIwjYT0fEPLgk1YtPRcx/PFhotfaB+9LU0Nr"
    "q5zZuJ7zLWt4i6AxIm5hFo8uWFBa+Og9r5PjHMWev8V+JANMUjqSRC0AbG93pAjAkcYcvkKQYAaUBN5eL1BTzairZuidd0XbhEvS"
    "14OaL0Tu5z0dwBV3okHwi7LnX0gQbhiLP3DKZgp0wHHl/GjJVb3tSGNdBZRjDD2mNkAAzALFGx0Vry2UCoaGpKwwACkEQfB/Z7Nk"
    "GzOsMEWqYSmjGe7Wg1GJBBnh9ufLUjqX2ypwHWGOtYSTCXwSWB8rY4lpFHNhegtgrYGxCBRi6wo39ktTLBcXPnbfGgixTAg8bFit"
    "Wjbv1Ffbm5q2E8jkgHnrloIjdyjoLAJwpDGH7+AHEvjbaxKzD9NQClsdv1sb2Fs2X2iPbsIermyWbC7H8pPN9OId2d5fV1dVfb6v"
    "2GcIYsCeIYlAByaVSM0slc0viehUzrHIZFhkxw7ClMvAacqSf+cVvS3VqaoP9RQLmmhwBzgG25gTE4VS8dmuoOoOZiYCDLJT6KLz"
    "tu1Rpa3MMItsCFxsDbgiHpsmXRdsNGzZhy6VLcplG1q+Yxelq4slI4RIipg7nxxnPhvzDSqWtgvIHWvWqDTnzNrHtj1c2JgdOuYI"
    "wJHGDb4AIATg+cBrb0occpA2msPaNTvA3gHNF7yo+UKkQUqnQ++fIO9qz/c/I4Uiy2ZQ5AERyUKpYKoSqVPuvrp4EzXTYgDI5Vg2"
    "j9IdncmwmDMH1NxM/l1X9J0Xc+OX9xWLhoZrv8rMMVeJcuBd88Uslf9+DkuMkzt8/Pi7LScW8yMnn77+EQDzH3toepz9Y7YHuJWo"
    "KVHxGIx5TA4Bko1hXSpblEoc7sRvH5DzRx/tA8DCR+/V2zou3kEfXwTgSOMG3wpA4Shg/UayM6Y5cq9pBn0lZjnCI1YpBcphfypm"
    "Apl4jJzeqPlCpOEmVgqt4LOa48/e8b2+G2urUl/pLhS0oMFz22YIJ1Pn3XeNX7uhe90Fzc20sTXDqg2wO2oNMzO1tUA2ZUOX7JKr"
    "Si2ucjO+9tiGIBn6fpOMV8neQvGJ12revI0zLGiKxTFIHbB2nOEhREQV91Zi4Yp7/gVExwLe+7YbuP3usnEeLATI/vio7QUySVoB"
    "HfyBgXoeprzywJsM4qnvgh6vvrJTrifxFIdvv6xlPb3WUc+/EtxUU2PfU5OUJ/QWTf/+WBjRQQAzCSkglCRyHYKSBK1ZVScECmUb"
    "Wr9R84VIW1rBljMslsQ2XFQoqY/E3djBnl+2RGJIyUCSvcU+U52sap5eO/O4O6/s+1rTpfTgQKA2AhYt2KJdIYOpJQNqBESlt7AB"
    "oO+4uny4S/TviZi7qLdYtJWiGjRkXmYppDAm6CMpPrVp02EBWgBMkeIbIOIMs8gC3QsfvbdDxGIna21sCLMB52ktQCKhaqq+xcbA"
    "lr2JBe5YAlnrr9uyB1sqYwsPHjMLpYQue11uyXYAQD6d3q45alIB2Fq2BJB0xLig0gYMy2wpfEQiGO8C+DKzrk0pVSjr/znrqqfP"
    "f/mXhx1rJK90lFBCADGHpJLh4lkbRtGzJS/gDdbieZB90hh6OTD6yVSSwuT+psj9HGmLeZQ5w3TWd2f03pbpPrdGJpZJodhYw8Ok"
    "AMneYkHH3MRhLrlL7726/BPD9G9E9AT6o2OzoWu5ZeDvZckiC85WAqbuv7awv7XOPwD8Tddxa3uKBU0gNdy2JRFBCKnLgf87sHhf"
    "NksvNGLqBF8NBDEevdduy3oKenr0TgOXmZnIVpo1UiXdaefSZZmZCab/WLa5p7wNIA9dcAwno8QOzU+TAsBcqV6erHOFCSzK3UGJ"
    "wTxGzZU3Dx43oZKJKleU+wIY37KQFEF4F8C3t2hvPvPqjsXP/duhsYM/+/xfnvv54d/Zq1pc0VUw69mKl/pB6zr8ZFXCeb4QdG/Y"
    "v/n10rC3EVEnqkjDjIss2UqK0aO3t/RcUFtd/ePeUnHYrlxEpLygZMGgqkTqS57vf+Huq8t/IOB+WLM8rpLPnnohdQ+Mjbo7w0lV"
    "hXex8Y9ncKOxfFYi5tQUyx4q0c5qpKdACgeB9p8WRAtqU4mz7ryyr6bpUvrv1gyrfhf2ZNfmBgOMp4SUjZu7GQ/7jFauxU4AV0gp"
    "ZcyV5DhgrcFaw3j+DhfjYMtWOEo4VUllAw3r+bBaWxDszgJ5xO8CWLgOUcm8VOp4o29HSotOOIDZMktXkpCEF5e9/ejTS197/Pn2"
    "N9/SnrWV8nKjn3AZJCT4oPkzph152gFzDlmwz4fi1U683BtEEN4l8F2zOJdOy8O+nvf56yDguRs2LDni18otdY4EWs5AtKFBNDYi"
    "rPmcho3aQEba6nzZTKY1w6qphW6843t9x9VXp87v6isERFBDaUAIi+/0hfCUiVjyVCVwatELUNDFDXde2dcBhgn7pwKWCodqX+yb"
    "jCckM1DyPPQW+wxAYmQ4MAOCtAmYCEcKkm5PsWRSsdTNd1zRR02X0c1TCcKVufS50VtbIwDXGJhiqWjK3hrSeoXxg98T4fOxGdM/"
    "5a3f6BPgbE9kNFsOnNoqR/cUXvV7+n5K1p4MQceoRHwaua7o34/eYSBvxbgTUsKCX159/vlBc339dpcWnVAAswVLV8L4pvC7f3/y"
    "fx/5f0//uXJM49Ijc+Pf+rr/lH/52cMb91358Wve/6X6/VMHRhDeNfBN5/JDAPrsm8OBtmUNuKUFHAZatdsplaIRacLVmEUI4cvp"
    "y0uuLIq66tR53X1Fw2Aa2ky9YuRIAFzyCpYrabpKunu5yjl54Pu01ghMgN5iwRAAJggiIUdmDJEUTgW+RETCtayZGaLsl0wqnrrp"
    "jiv6MFUgvLkpAYk/W99n8HZGKm8ncOEHy4TAwyzdVcvmnfpq/68vfPjeh/3uniqnrmaR7u7FO02AR2KKZaeu1jGe/7w1+jPLTzhr"
    "FRCmQFHZP9Z6fiUiG8eOHZCZSUoA+BMArJsxY7t5MqEAJgKkIiy9+q8/e/R/nl3lplQ9LOB72sCO+f4IuQmVgEDyubY31/78c3/4"
    "f4vvXHSxm1LV2rMcFaPclfANU3srY2AL0GYj6Eba2YccxNzChsGCLqXFS64ud8Tc+PXGWATG08OmB4U90SRthq3PRvt26AdXnJKy"
    "8gsjjX+jpCOJCL72n1RCHsrgBFdSo4gAY63wphiE+4OKVFk/Y8huEkpNZ623DkNmK6QUOwLc/qvd0NoqAaD9pKZOAKed+Nh9LcJR"
    "F4PhcBCM9L1WxuPClEu3lTe+/dWVp35h4+xczu1Ir9GP0mmbAPyh8tohII8wZgZ6BYT1PDaGHxu4WJnUALaWbbIuJl7849rHHv2f"
    "Z//kplS9X9IWFmUIxKe/u6bKajsmLkehQIWNflDu9nshEHdTqmr9Cz3rV/36hbtPvmDOudozPPEheXsOfCvgjdzJkcZpYU8McFga"
    "8mK64c4r+552pPPT6kRqVm+xzxKIsZU9xUrg1g42AGDLDFudTKmS53V5gb/EVc6pAMVNxQoe+PlTDsL9kdBEGxY+eu+TIh5r1IUt"
    "I6EHwSWZEKbsFY3nPwU/WL4t4A6sPrW5GEYlDmgZUcuJjy3JC+neKWLuodYPLAYEZzGzVcmEMIFe/Mi8024GgMrx+v2fM7AM5nYD"
    "OeYK3dM3cgWhSgS08fxOJvfPAxcrkxrABJAJLD9xzyuPClG5iRblBf941NEnf2X2p6Qraq1h0CjbADKIhSAmQcGa+1/9w53fevQh"
    "G1ghBJKP/uTZv74v/e5PxKqcpAmYo8joXQPfSJF2wQzDlAW3Zlg1XUoP3ppZPw9c+8NkvOocACh6BVtxZwra+cU3g9kygJiTkPGY"
    "EGXf3FfyvdurE8mLGbSv55eYSAzbuGCqQXhAINbSbQRiMTlK28AsZun+YYeAOwz4AWAxr3JuonlrFq6452VRXXUY+4Ed1gQu+08h"
    "kxENjY0iSwOuIxEPLIO5vUDmsncSwN8lIRNszBaWNxNZmYhL01dY8eiC0zr7K4BNagAzg6UrqNTllf+24u23rYWrPWsSdW5s4eIj"
    "z6nbL7VXscuHEx+LZoUEtgzlChz3qYM/+eR9rz39Qusbb6iEiPW+Ve4trPfWVu2VOET7PhPt2VZwBN9Iu5uasqQrFa/eBPDp+64N"
    "fsLM3447yVOVJJQ8D9Zqw+FKn7iyt7kllJkriTE2zNAI3dGJWEpKCZR9v6NUNteVtP5bVSLxS5A4wPOKW+YiT2EItzc2hmARdKcu"
    "FL9HIGeE+cCqeNzxu3vqly8449WG1lYFANsF3BE0C3MNOCPwGLlbq2fLhCSyWTtzzpxtRTiPCOTGxjabrQB54Yr7N8iEe7Eply1o"
    "mHmwsiXNxDkA3NbWJrED6WUTHAXNrANrAcBqa5O1bpVKyKpil8dswcby2DSyA+AVAo5XuzTzkKr6F1rxihAirq1m5qiqUgTfSLuz"
    "mpvJMDO1tIA+eiE9BOCh+64NTvUDfI6Iz0zGUzVCAMYCvg7A1sCwtputO2YIIYUUEkq5UsnQLigHvg6M3+ob88uqciLXlKXynVcV"
    "zk+4zgHdhaIGtp06M6UgTGQzzCLb0vLCiafN/YtKpubrUskMdUMTIEypDKHk5Qv/dP8vG49r3JgNqzSObk6grMWKe7b6GSSF3clz"
    "2wzkdgANra1qZuN6XrvC/Ccp6TKwZZFnZiYphe4r9CmEBV3aGxunXh7wZvcBg5lhhSQylse0chWF6QRkNBsM9JtEO78RfCPt9qrk"
    "ZXIuzTKdgyUKQXz/tYX9NWO+LvsnA/w+Y81sIqSSblWCN/8uUPIKxjB6YMovGENPEdHDUrmPnf5t6uj/jlyG3U9cQjfe/r0eU52o"
    "vrnsl4yxVmzLszaVINzW1iaQzWo67b7/Fo56P4rDhM8QkQ0C49bV1gWdXRdkibINra1qSBvASat0LifzTU164fK7G2QqsTDo7bPD"
    "pZoxwTippAp6eu9pP+Hjb6VzOZknmroADnnINI4fDkT7vBF8I+251nCeDAjIpVkiDZzeTK8DeB3AnQCQu3ZTrRPEa5hxaFn3ARqo"
    "qqqCtfat+urU2qZvUtdQIyifh2huhm3Okl9JgfrvO67oo1Q8dZO3m0G4vbHRgJlk2z13BrLvGqHUtOGioQkQQV/BUtz95oJH7v9l"
    "+8KmF3d0f3RCxEzI5zF31SoH5u0fbnU2YwjWGgBu2tmvi5oxRPCN4BtpzwRxHshkMmLOnBaasQbUBtjmC6kbQDeA10ZiZS7Hov/9"
    "FAJls9XTlCXdmmHVdBndfMcVfdjtIEzEaWaZbzpjw4kr7vkPp64643d1b+GGBhGx1lYlqmrhF24EcGrHFPA3NrS1yXxzsz5xxT2X"
    "OXW1c/2u7mGrcDFgVFVKmt6+tmULzmirLC52uExuBOAIvhF8I+2xymazFgOS0Pv3iufMGQyLNZsLxBBvq4Xh7g7hPGDBTPHHf/cj"
    "r7f3qyNawUQy6OvTbm3th05ctiSTJ2qZu2qVs3revGBSwre1VbU3NekTH15yqkrEL/d7erdeAtNaMDlZAOjI53dqcREBOIJvBN9I"
    "kQYYbhgh9WJHCsTs1hDut4KPP3XjiSvu+Q+nvjrjd3YNW+SEQMrv6TUqlcosfPiuRx6ZN+93c1fd6Kyed/6kgnD/vu8JD94+UyTc"
    "X1hjQNYOm6HGDKOqkqO2foGd7TIRKYJvBN9IkbYLwp+8rOrmQrmwOOYmpBTChglN21wIDIXwef2fN2ms4ExGxEX8R7qnd51w3BHT"
    "b8haYYOARVXithOW3T1/9bzzg/7UpEkD3+Zms/DhW+rV9NS9wnH2tp7Pw6YdhasKIEzeaRmN9RsBOIJvBN9IkSII75wVPGcO/f74"
    "Uzdarb8m4zFisB3pRKzWDKbpTiL+4AnL7p7f3tSk56660Zno02hobVUhfO+tp8T0B2UiPl8XS4bE8PnbzFa7tdVSFwr/9ciCM9r7"
    "4T3pAMw7u+E+3lP6TsbgWeIpHT0dwXeSazsm5Ml2vMwwYGgGG5LReNjTIJxvbjZpZrlswZk53dObd2tqFLPVI5yHMOWyBVDvxGMP"
    "Lly+5MTV884P0rmcRCYzEYYg9e/5ntR++yyKywdlIj4/6OnRI+37MrOV8bjSfYWX2PKFGWaxI2UndxmAS8ZhYgp2GMEEghinuSjc"
    "2WFSO1jtisJlD8wUahkWwXcKAYw1AENSEYtJXIltwPEysyEhScWT0knVuU7CkbBRPMkeCWHAZpiFhvtlXSy+JONxyTy8JUxCCON5"
    "ltnWUzzedtLj938j39xskM3aikt6l4z/dC4nAXB7U5M+adk9i7gqtVq4zvygp9cQCTXS+CcpLDOMLQfnLl94Vm+/J2DSAJgInOGM"
    "uOHYn3Uz+Hnlqq3anMzYHMAvBEiXdMAWVjoSzLBsmcfiZS1bCIAkUanLKw+60XbkB4AZLKQQflkXLPHTAJBGfkpVzorgO8kBVlWn"
    "VLzaYauL0MbDZEnV2MrxOskayUDRBN5K7ZVu0H3ep4Cq1QBTPh1VltujIFwB0KMLTtvEgfcZMIOkoJGsKCIS7AfMfqBkder6k1Yu"
    "/fWCR+7at1KaktOck+P1DKRzOQlmkW9uNg2tGXXyqqUZSsaWEjBLF0tbjXhmgnHrapUtl7617KQzH21obVVjkdM85jdvDjqICPay"
    "Z8WLQtICYNhOOGQ1c7zaic06rn5a99q+bpVQid515d5nHnrzwfel331mPKUkY/Q9iirDgIQivPrYulVPLnn1JaFEXJe0SdS6ycQ0"
    "d4b2DUYoyM7SEaRL9i13bbIXlbKfEXwjbRfAQLYyE5EQUko3LoVywNZClwtFE3hrTKCXQfDDsdrk46+2/WQOgDoQzGQ/XuGqVfc2"
    "J18d1mMUaZsQ3p2io7NENs0s80SPLXjkrvOdqtRN2vM0MYaHqQgBHXT3GKe6uhmEhQtXL71004s9t+Sp2QeANLPMo4VB2RGj0rdL"
    "mYxIt8yhPNK2v0rVySuXnmoFrpDJ5PG6u8dW6jmPDF+22qmuVt6mrpuXLTjzhn7X9VhcuzEH8BqsIwBgYX8H4HMjPZLWMCfqYuLo"
    "jxz0no57X3vWAgkIxO/81oqHnrznb0/PPKKu1nhm9Da6BaRDKHV63p9v/9tLAKRKCKFLKLznzAOPrp6ZrPMLAdPw7j+rYpKCkl72"
    "vaaflXOcls3Im6nwoHMuLak5H8F3CgFMSnnErjxegEylm8/OApcaMixnzgHnm2EBisbIHgrhPJGZu+pGZ/m8s24+cdmS/WIzZ2S8"
    "jZt8AtwRTwRQQU+vEY6zr4rHfzL9EPzTiY/ff331BtySJ/L639rQ2qrWYjWBM8Cj2xjWIErncrK3qkqB2YLI5ivpYyevXHoqC/o2"
    "pDyVAAT9RTa2csnZ2sCdVucE3b2/W/aBjy3OMIssxm6BPOYAbkG7yQKwQfBQuY/6hETKGmzR6o8EUbnX5yM+tF/Tuz4w87G/Pbpu"
    "rZtSVdqz4oX2tW+80L721TE+NCEEYkIJoT0bAJALF8/+BAjEgKXhFgrMgg0THPGbKcWCDAQ1503uwiPnRvAdN89b6KIFLDOL0QAM"
    "aEM7Gi2ujRPM+K/vmGBJSJJu3JFufOeAuwaMLNn27NSNjYggPLZaPe983dDaqtpPbMye+Oh9+7rT6s7zN3UZYhYY4ZyISHIQcBAE"
    "VsbjRzux2P8U9va/ffKflt5mofKyWz7X3tSk2/t/YcU9W7kwgJTwKlHJBgBOXPXQgQSzCKC/h6QFQinovoLt/+5tzYfutDpH9xVX"
    "evDOqTSiALLZMZsP1dhPTOAcp2Uz5dde9vTZ98br3XNKXb4e+l1EIONbjlc78U/964J/uPX89v9c+2TnBgAJ5YqYcMSYOrOsBXRJ"
    "G+vbglBCffHXH/r8Xu+u2b/Y5bOQW4KJGdZJKPL6gpf7EvYPYKY0aNLvb3EmI5DN8l0XHz3PkfxHY5HQOoLvOFBMqnhSEkgyjxpg"
    "Yd/NWGxcLF0CGWvZ2jAewwqIFLMpGx381RpeEQE3gvBYjbawVjSwjD62eOFj9xVUIv4NU/YsW8s0Yl4tEQHSlMvWlMEyHjtSuLEW"
    "WyheZlJ4buHKBx5U8dgjfnfPUxj5uhAbCxg+8IRlS2JSykaATiEbHCOTiSQbA1MsMcO32wIvmJkJxqmuUqZQfJBL+tMrT/pk58pw"
    "bh1TBozvBr60PzaeaR6pq5GQROXegOsPSB3wxVs/dPFf73j57kd/9twTG1/q7YNv7eaJaQzWBQA4tVci+b70wXPmf/6wM/c6qPqg"
    "Yrdvh4Nvv/PBiUsVeOa/rz8wX8pxs6SJ2JvbYRdEltEC8IXBBhby6Zgj3qcNLLbizI/gu2MKHJAyXLR++XkGHmbwI5MGYGGT+bBn"
    "LUBCSqmk61TXA66gOIDq7lf+8rXadx/xxN1/V/NKBNwIwmPtGgKD0rmczB//0W8uXHFPh0ylbrK+DxsEWw106ge0LfvWlD0mIili"
    "7lEi5h4Fy98gJTUzrCmWsEULRCKyZQ8AfuZWpRxyHHAQwHgegt6CAYUW7xY1q7d8fCwRkVtfp3R3z80Pv//0xQCAcYBvP5jGRRUr"
    "2Fz29Nk/S02Pfb6wqRwQDd/A2RpmJy5JxSQKm8qFvvXltWwrjXzHCL9E4GSdu1dyenyaEIRyXzCiVcgM4yalDEr6eQr4aMyZrVuQ"
    "5akCpP4e0T/9v8fUzagOfhtz5fzeotZCbFkqLoLvjiudY9fTG/a6+zMz3twWwHZkgShjsVOM503/+m9evGzGge+eUy5svaH7sMAV"
    "UirXhXJCr49f9IpM9JSGWvHs0lt/fufVX34DKLzdb8Y3ZLAzxxtpjNUPzTuu6DtvRyDcb7BJIWzMTchCubD4k5dV3czMRDSxe/L9"
    "wUonLLtnkYw7P5Wx2Czd1xcGZ9F2hdcyGMzEFkxEogLvrQWNE4GttSDYsLDoyO7vLa+j1TIeV8ysoc23H37/6TcMcDuPy7MxbgBm"
    "BrUgQ94bL9XHy8FKFZMHe33akMBISc4MBktXChXb7mu2Q9K+gfYMg8M96OHtXrBUYKEklUt6wdWzc49mOCOylJ1SkxNnICgLe8uF"
    "76mvVebB4SAcwXf0z89OAnfnAbwN4HpFrygIayDkMmI8DKhV2ZPo1SEfQS0toGwE3N0IwpaFkBxzYqLolS+o18mbGwFLE3yP05yT"
    "eWo2J7XfPouTqZ+qVGKR6SvAGtNf8GL7J3oGb0c7Wd5RrjHDEIFUTbWw5fJztqy/9MiCjy6r1HgeXRT2RAEYAPrBdfHT58yLJ+gh"
    "MNUFnjFE2ErIN7iC43HwjoC2NpjZMgsprJtSstjtLb5qdv7mfkt+Kj7QW4cwBzVJ5UTw3ekVJmHsLIyRARyO2lEBFwBlWllm21ps"
    "JYAkuse7HYQJlo1OxJLKD/weQB9+xsVV68J5b2It4X4IA8DClfd/TSh5hYjFa3VPL5jZVFzPtOsfYRiASVWlBBsDWPujwsbuy1af"
    "2tw9lqlGEwbgEMINKkvt+tI1zWfFa52f24CrA09rIppUlXOYYUiQiKUUlbv9q66Ynbs009qgsk3tU3oPbFgIl4xXl5KxCL6Tx5Ie"
    "BOD8i5fMOOjdR3mFIpNUzo4DlynTCjmnEbymBRxZurs/hJnZuE5MAryp7BVP+1SmbmUmw2LS3HtmAloIlLULHrnrCJlMfBeGz5XJ"
    "uKt7+8DMmrDdrunRHAdzGIxIqiop2Fgw24fYN9c9cvzpvw+ZxWIsimxMCgAPhPDFT6XfH0+pu1RMzir1BKZilcqJHRdsAbJuQioQ"
    "dFCyF3zviNtu7j/m3cJYq0D45m/OnrZPiu6fXqOOX9/l33jm1U9/OYLvpALwh4znTfu/v3npugOOPvjgQhcQeBFwIwhvHcKWrY05"
    "cUHgzpJXXPSpTN1KzrCgSTgOBlrDJzx+z9FKqH8C6FyVSri6UIINAguCJZDAWFVqrOToAwwhpZSpJGwQgI19iIj/5Y/vO+0hoNIV"
    "KZ222IUeg11m9ve7cr+9+ox9U/XJ/3Zi6iNsGV5fwCAyAItKPPo4r4DAHIYpWTDIiUup4hJByazRnj7/iiNzy3YHy3ckCN960dF7"
    "1yr+h49eseZqDsPcEMF3kgBYyg8bY/b5yi1rTpt11OwNXo/XKmRsdQTcCMIjQXg4+E6avsEjWmSV6lQVEDc8fs/RLN0vWGvPkTF3"
    "f5ISplwG+wHz5syTSkBV5a8jgTZ8OsiGO8HMYAihlBDxGEgImFK5B4KWEPgX/eBFJiPSc+bQaLoaTXoAh5bwO8FMLS+c82nhiK+x"
    "4RPcpIL2LYxvYA0zj2NnGKmEEEpAxSSsYVhtn7Ha3LrmT/a6fHPen8p7vtteCL5TSpPDKp8ReCeX6gEkALwZATfSyBA2gkgSszWu"
    "E5NTCr6DrQKRzr8Dvvc/en9N3KFGa/kTRPRBEB0oE4kwMMgYWD8I/64N85BQaAKBlBQAIFwHJCUgBaznwwbBRiKxjAl3SWUfaj/m"
    "9NcrEyKl83kxEeCdEAD3QyAsGBaa+Znnz15Agj4BRgNbPpQE1au4BNvR14HewlUTAreLiN4E8WMAL9mgu5f+6PCl3tAFwu4qZlA+"
    "nxbNzbvnImP3uEdMLW0RcCMND+GyX7LGWhtzYmrKwncIiBvaGsXAoKePrVqV7OYNR4OwAOD3AvRuq/VsIlIkRL2IuYPSkZgZplTu"
    "JiEshHgBxrzOhD8RxAptxJ8fXXDapv73VrohYSLBO2EA3nwROC1zGLz3eH3nF+o2vV06LJ5SVeU+PXZlQjSgFGAtTHVVXceB+3Z2"
    "DrRyK1avRWQRRpocz2M0DiONCOFkLHETs4XldwKupix8B688KY28AIB+9/RAnbLqodpyyRNC2EORTFZprwwAUEqBjTaiaDvwrmrd"
    "fnBT19DfzTCLtrY20d7WZscrp3dKKp1Ly0xrwy7rBTkQujlOy0q5j0iRIkWa9BAGgDuu7Pny737ov5H7Xtfcgf++W4mZ0rmcbGht"
    "VWnOSWQyOxKQ9c7vhi0IJ+0cT5PrmoOa82mRTgN5AOkx/vx8Hsil8zaMPIqsjEiRIk0xLlWim392Yff0L1xbu3GyRjuPF5QBIJ3P"
    "DwvjfDodXgeKunJFihQpUqRx4VAIokyGRXQ1IkWKFClSpAmAcKRIkSJFihQpUqRIkSJFihQpUqRIkSJFihQpUqRIkSJFihQpUqRI"
    "kSJFihQpUqRIkSJFihQpUqRIkSJFihQpUqRIkSJFihQpUqRIkSJFihQpUqRIkSLtuKJyZpEiRYoUacqIR+pgRwibzUeKFClSpEiR"
    "IkUWcKRIkSJFmvrWb6ZBwduvGjGH4QUhv/r/HgsCyub7ptL5RO2sIkWKFCnS5AZvOi0BAP7+JyAmX4TvvQhhw1fgvYCEehG+vDWE"
    "dGbKcE2N2wXj3cu6Jor2Fobc4EFdrylqgh0pUqRxNxmNA6HqIQigCmfZAkIAhNqpdjrjBuAIWLsbb5nygFjTBkIjbJbIDlxhZTIs"
    "5rSA1rS1EdrabDabtdFVixRpnJ9LgJDJEDo6COvWEWbO5JZ8nrPA7vn8WcEwlmFhAdtv6RoYKwHSEYAr1u/vrjulxuOySMUlF8pm"
    "ylrD4fFXUarc19uUbdd72gOeYRZogyAiDcD0//sPX301keCaeHd3N8jX9sJ51I3sO7+Xy7HMI498c7OJpslIkcYBtLPzTFlYZLNb"
    "GDucTkvK53fPZ49AABOIaMC/hP+2JwOYGUQEvquloTaRwp9jIlFb9hlKOlP2Xpd85qpEQCUhzwTwcC6Xls3N+T0CKjlm2UxkANh/"
    "e25DTWC4UQjZZLV+r+kyhxWlX6VEDIjF9L8+s7GDiF6y1j6sJB5qPpxe7/+MNGAjF3WkSDs5r2YygrLZYUH7YvqU2oRw903CPaAv"
    "8OcT0SE1jjpkrVf6FoCVm3830p5jATtxQ4AzXQqqZgZoCu8GEwNSCAjBzh7zwDNTC0DNROa6v75+RCxV84+B753jxhP7S6VgtIYJ"
    "fFhjQUKAQFCO2yCUagDji16xr+f657qWmCD4WTPR7/st6SxRNBFEirQT8B0GtIe6RO/2DB/FBtPJZVEXcyFB6Ax8LmnxKgAMB+1I"
    "uzmAK9ZwoA2zscyY0ulObLVhwXbPsOAyzIJCUPIP12y4lKT8lhtP1NogQLmvxxKRDddURMzvuHy09i2BmJlJSFnjxOKfA/Pn/vWZ"
    "TT8td7/17YuJNmaYVZZIR49dpEjbMfM0NCjKZvVrn/zo4iqSVxW1qSWHnfqYC2ZAM4PJQFtGjx9YAdKuFMJafi1ZLvdxlGa65wKY"
    "Qg899f99yj4EeOc89gDLVxCRvebhJ+pjM/b/VSxVtajU04W+Tes1QJJICABi88bLYNeG7P83NoZLPZ0GDJGqn/5FErMWXv2nV8+9"
    "mGhlBOFIkbYTvu3t+rVPffS8GqVu9GzoPOrxA0uVAEhmJlAYCiyIBDNLVwhZtva1WQ89VIjcz5NfUR5wpEGW77WrXz4qMeug38eS"
    "qUWFzo2BNYaJhCLagY0EIgJIgUj0dW4MhFCHJapqH7zuz2+clSXSOWYZXfFIkbYLvjcVtTa+MbYftBQaToqIJIU7fJufTRE+pi8B"
    "ADo6Igt4T7WAtzI7T36bd0974ENXMsc6Xp/uIv5rx42/JwSnGPW+NxE55UKvceOJejeZuvXaP7/a2Ez0eLQnHCnS9sFXA0JszwKY"
    "iBURiPllAMC6dRGA91QAM2AZbAHmgXsRgjXeyaCehCiCYCaxGcSV84AUu+8ecB4QawCuMvK2WG11CF8pHfDYnLIQQgZeyTixRMKJ"
    "Je/5/lMvH1MA1kUQjhRpO+C7vVYLM/lsIcBrAAAzZ0YBWHsigFVZE1KoTrhKaMPvREEToYw6BL7PJMQkalxBAFsI6VBC+iSsj/5C"
    "XpZZJF2FTb5Ru+MA6E81uu6vb1ycmj7zlL5NG0LLl8f23hAJGXglnaipn1ns9n+WJVqUYY62QCJFGgv4hrMYaWutJFobXdE9EMD9"
    "1a9iiPWU2Z7iBVZprQEoWCmEJWH/cvD3LnOr92oqFbqNICExCYKkGWyV4wrt+28f8sZ/fWkv7y9lDQVpDYcWHGCM9xcASKfzu43F"
    "lmEWzYD9QcfrhwuR+G6pp8tiXAPzhCr3dutEde2Hr3ty7dnfJfr1gFzjSJEi+O4kfBlgJYQoG9NbssELAID81J+rGCCk0wL79CrO"
    "pYE/b8V7yqCwZnSH5HTaIJe3k70i47hMtpWKUQ8P97Ov/+6+jmnBxicpvtdefuBbogl2R4eJyixiSQTwPnfuV69/aHsWGbuJBIi0"
    "fWLtl5PTqmv6Nq7XJIQa38vNxMwgxncyzPk1Uf/OSBF8RwXf/o+SRKSZNpU3+cWpnILEACGXFgBAzXmDsKKXwY8AvvDTxRFjhwma"
    "+t9bcQmEjRnaBFrazWScu8ftJuVy6cGRrnkA6bRsbm72M3f97e9iVfV5v1TQDFYTefpsrU7W1Ktib+cN3ztj/2/mcjkX2LLSVbo5"
    "b3enZs/MTETE1z29vpoC86x0nX2M72OHop13/tutiiVYF0snfvvYWY9FVvAOrRcpj7SYgXXUhkbbgiy3tTXIxsaZ3NKS52wW0Z76"
    "ngdfMLOpdhzZo/UfD7j9voapmILEDEI+LWhApUHOLE4CvUfDigVgfi+IjoXlYytbZLSZ2WFyZBcMt0HQn2BpBVz/z5TNb9r8Wbm0"
    "xJrZPJmuy7jBb9hyjfm8ybSyyjbRby5d8tp/1dTPvKC3c70W42x1bW3QxlM1qtzX/ZejP77ft9I5luk0AqLm3d4qy4fLSCO1bnCr"
    "qmd5vT2WhNg13giGdeMJFXilNIDH1kQFA7YLuI1otERZ+84Csb1SfntQjXJqbY2AvCfBt19TNQWp3+Ilyhsgb/hrX4uhdtMiAGfB"
    "9H0IJA6Eq0LzxxjA2C0tqbA8UD3izicgxCegDWDURr783EcAWoJA30/Nt70NVFobThL39C4HX0sjzJwcy5d5w4Wl3q6FsUTqvV65"
    "YAUJsWsnNmapFIzRvWzNF5qJTCUXdo9wifZDj5lPE0oBYTSy2EUPnAh8D2D64I2rVjmLAZ2N5uTtAu7yVz88TZA81ho6CUQNSiDO"
    "xI9Joj8CtHrefve+2tQUAXlPgy+IWIKs7AfwFElB2tw0ojlv+KJz9oaS/wfYdDaUPBJEQKABbRnarzwDLDDStiUzoxzYcF8RAlJM"
    "h5RnguhMML/Nl332Hmj8G13zy6dAoUVME1zXf5cDmIg4l2N896wZvZfe9fLfC6VWSqkQFnzYpVWjTTxVq3o611101VkHPpFpbd3T"
    "KjTZiu9mttUGu7hkN5nAB8AHvymnp4ioq98lHgF3eOCyxckMOoksjnUTcpobE9CawZbhuOIEo/kbxYIuPvra6WuIsIwEHhYsVkVA"
    "3gPgW4GPkiRswM8CmBIpSJxpUJTNa06nXRzpfAegr8FVMxEYoOTb0CjYDFzVb+xubV4BQW5+j2GGCcLxLWlvuOofwfrzfOlnboEN"
    "LqPm/BucyQi0ZHmirOEJWyVVXNH6siWvfSNVO/36Yk+nJiK1ayY9a5LV9bLc2/ObljNmpfuPZc+Z9JkIwHXLnqkSNfVPyZh7oPE8"
    "i10bEMcqFtPaK5347ffsu5LfqUG9BwL3HW0BXMaxsQHA9coGOrCWQDZsyQaAiQEmIYWMxQUcV8BoRrGgiySwBZCHzgERkKcufCs5"
    "JEGd4zg9OliWKOHjtffd11WZ3HmyPgNoyRBls5Yv/vQiSPFDOGoOfA0YoxEGh47tXMShAxsEhbgLBHodLK6kq2750SBLfE8BMPBO"
    "Dmrmnjd/G09Vn1rq6zZEQo7vzWerHJeYeZ2Cfs8lH5m1IdMCymb3nIIQ/dZm5qlXp1Wx+5JQqtYEwa71QDDbWKpK+OXCKd+as8/v"
    "d9dArLEGLoPESLXJmcFEbCMg7zHwZWK2MxJxudHzb35mfe8FTe3tuuLNmpzwHRAcxpd8ugVKZgAC/EADJDH82GYANqzptFU4Mxim"
    "svagEd7HYDaQQiHmAr7OYVPfBfSfd22cCJf0hAI4k2HR0gK++O63Z8aVeJKE2EsHHo9rahLBuLGULBe7PnzFmQc9lMuxbG7esyJw"
    "+wF8zROv1CuKvSiUqp8IALvJlNClwgf/+T2zWndHADNnxHgCdzvgP2og9/f4jhA6yeDLbKUQIiYEPGOys26/r6VCqkkPX77wM/VQ"
    "9CvEnEUoerZy1GK4OQIghiQJpQApAG3CfeHhJAiIOYDl8H3aWITbWmIL1jEYYINETEGb5+H759K1uZWhW7x9l3lDJ7S6UzZLds4c"
    "ltc07/P2pfe8dkEyVpO32jc8TsFAllmnqupVsXfTDVecedBDmdZW1dy053bmKRvLVQp6Qho2EwHM1lreLRc/GYYgytrlT314GleJ"
    "4wTRScPt4Xplg1JR23JxIHBJhJPG6NpwheAmWelJBmOYS0VtS4XNQE7GYmK+44r5I+0hE937agXC/ZZIpImHr3GEkI4QumTMBfvd"
    "ft/NnE5L5CdvquRg+OJBxJ35KJQDEDlbXApmC4DgKAElgbLfC99fBaY/gpgg5GUw5p12bMwWrhIIzFMoebeCaD6I5iPu7g8G4AcA"
    "w4T7w5sNsbBhTNHTiDuHwXUf5AubF1F210J4UkTK9e/BXrrktf8cr9QkZjbxZLX0S31/mf2xWfPyeSCXht0TA39CQLBoAfhfnnzr"
    "kViqeoFX6DVEtEu6FDEzC6WIjen1Y/aQSw7fd/3uFITVyg2qidr1H5//yHnVtepaa3haLCHH3MId/X0Y2ULWAcNaWyqVzM9PfNcD"
    "X27lBtWEdoPIGp5Q+NpKvm9gbWfB6I+/644Hlq2aO9eZt3p1MGmvw1D4us58lLwKfLewSy1cGc5Dhp8A838goAfo+7e8DgB84bnz"
    "4dKj0NqAK0Al0ogphXLwEF1z22nhd55bA4NGgL8K0AehpITnh2Af6uljNnCUBNAJ319E1+ZW7qo94UlR33i8U5P29JSj4TQHICKy"
    "33/irRelkgt25cqZAJbKoUDrt/w3vF7sRvBlTkuivG7rWHRCMiVv1Jop8IzxypbH0sIdWqp7Z5wYW7OQGUxElJi+V/z85S+f9swC"
    "WnpDBcJRL+cJgy90teMow/b5kg7OfdedS1dWvmfywpdBQAuz99J0KPMAXGc+ip6GGAJf5jAINOFKBPopgL+DZ4Pf9kOQFy92MGsW"
    "I3huGmLx8PnpH/TMLlwHKAe1nGlQWHsEUfamHgB3A7ibM59/L7S5FnH3I6Fr2g6xhknC1xauqofrPsjfSZ9G388/viuKmUyKYvj9"
    "k+93z5rRGwTFv2e2RkrFzGPWEcDEU7WyXOq7KHvmAf0pR3t0cEl/HrAk+l3Ft7grrTDrxOLM4GXZpoPLud2kL3UuhK9pe/G0+VX1"
    "zr2Wmf2ysSCSICgQyVHs58JahjUMaxlSEpQKX1LRoJ/v7FMzAMiKiCQzuHOjpxMp5/pHXvrIeU3Urlu5QSHSLocvM4K9Yq7yjF25"
    "lr0PHHjn0tBKa5/kC6J8OjR0RHAb4m5o+Yoh2S4MA0cJSBHAD1rwjD+Xrrj1AcrnDefSkhmEm27SlM1qWHoc2nwQgf0gfBO+AvtB"
    "+PqDsLiAsu0aN92kGWFd6BCiP3+CrrzldATBpwF6E3FHVoK1BpCQBAJjQFQP17mHLzpnb2SzzJnxnZsmVbL2eKQm7ekpR1vxChAR"
    "8ZWr/jYrnkg+ByBljdklpSjZWhuvrhG63Puxf5o9677dIQArx2nZTHnT/sypBydrYquJUO+VjCUxuoDCfrA6jkAsLiCIYAyjpydA"
    "4NuwG7sg1NQ6cFRoFHiege+H60shRpteCpYSNlnlyK4NXvrkw5f+ZhXPdebR5HV57k7w7Y90nh6PyV6tf7KhTN846u67eycqbWaH"
    "jj2TUZTNar7o7BYkExkUy1u6nZkNYo6E4eeh7RfpmluXAWObFhTWgwbCtKdzZ0Hgp3DVIpR8DRriBWbWiLsKfvAQrvrVIqTTYjyv"
    "M02+iWzsUpOilKPtu9bff+LNXyVrp51T6u7UGO9cbGar4gkKvPLfZK0/558POKDMA7wgU1EZhsgS7MNPfLQ+Ng2/dWJiXrFXGxKj"
    "21M3hhGPS8RiAps2enh6TQ/WPNGJN98oYd1bZZSKGiQIUhL23ieOGXvHcdScWsx5bx1m7ZuEtYxiIXzPaJZVzGwdR0BI6u7r1osa"
    "j1y6sn/BET1F4whfZiuJOK6kLGt7w6zb7/1mCBQImuTpYf0A5Qs/cwpi8rfQ2m7esx0I30RMwg9WohCcRtfnN3GmQSHbbkbaEtvc"
    "qCE/5AdpYFt1ngcGV/HFn74Jydh5KHjDQzgZVyiUW+ja27LjmZ406QA8pqlJUcrRdgH4uifebIglUn8IyiUGML6BWMw6UVevCt1d"
    "l3z3PftcPdWt3wxDtCCDR15dVetKPJhMqvk9Xf6o4NvvQq6pcfDSC734w0Nv4fHlG/D22hKMqbifHYIYkB8UBBaV7pmom+bi2LnT"
    "0PihfXDc/GkoFQ20tqOyhtmyjSWkANBZLpgPLzz0gVURhMcPvpbZOkKIpJLoDfTiqRDpPAiSmQwBHQqBehKOOhx+MLjQj2WLuCOg"
    "zUpoLKJrb+3cFdHHnMkIdHQQ5fOGL/70TYi756HkDTY8GAwCQwoDxnvoylueHa/94Em395bNks3nIa45c5+3A+tdoByHxE7s11pm"
    "nUjVSa/U+07KUQTfQWomMjlm+d337tvuFft+mayfJpntuLkWmdk4iaQqdXc9X6S9f5BhFmlM3UIPzKA5SBNR1krwzTW1zvzuLj8Y"
    "DXytZShFcGMCv/7ly7j8O3/BHb9+BZs2ekimFGpqHSRTCo4jINU7+8DJpEJVtYOqagde2aD1obdw1eVP4Ec/eBqlokYiqWD0zs/b"
    "JEh4JWOkpHo3LnIPP/HR+mbKmwzvHvv3kwy+JqWUkESdPUFw9n6333czNzQoyufNlOjIlkuHsPLUt5GIHQ4/0IPgy2wRUwLavrQZ"
    "vum03BWpP5TNWuTylnNpSVf/ajG84HYkYgo8IB2SQGAwlHRgzL+P6/FMWstiFKlJUcrRDkGRWgDa6+meeh/+ShWLH1zu6zVCjG1F"
    "MraWpVIslCKv7C+48Jh9Hs0wiykbDMegVjTIJmrXy185/abqGue8ns5Ak9j5zAJjGMmkRG+Pxr//4GmsfHQDqqocKEWwloeJfO5P"
    "g9xyWEtJYGb0dGsc8K4k/u+3j8KRc2rR3RVAylFZwiZVraTn2ZWmKzjthDkndLUgiyztmRWzxgG+uspRyjKvLQTBmQe+E+msp8Z8"
    "Ugnt/6dPT0ccz0KIehg7MOCfATCUMCgHJ9P3c49ORAWq/n1heM/XQmElhDgEgR5ajtfAVRKe+SBdc2vreOy7T9rVa0sjTC7Hsprj"
    "F5Z6u56IJVLKsrXbHgBbphzNToMj+I6wAqtcl6/Nrt2oS8Vmo02XG09IZjtmA42tZSGVdZMp4RUL5194zD6P5pjlVI5EX7V6sWqi"
    "dv3ISx+5ftr02Hm9XaODr7UhfN94vYTvXfJXrH5sI+rrXQgRgnkgY6WUEEJA6wCBDkBEkFINSm80hmEtUFfv4K03y7jysiex4uH1"
    "qK52YMyoLGHZ16tNqkrNR7W6jyjLLchU0k0i+I4OvtAz4jHlG175duDPnWrwDSfujCSAEeevIBGbBmPMoGw7Zou4K+Dpq+n7uUc5"
    "k1ET0ZGIslmLjg6ia2/thDHnA+ivmjV0ggTIXgYAmD17zBkyaQE8itSkKOVoB5Ulshlm9d25B60Kij1flI7T68QSkplH/eAzsyEp"
    "4aZSstjdddWFxx1wc6a1VU3lfd9WblDz5t0UPPLSR85LVatvdG70NEaxd84MOI5Ab4/GDdd14MXnelFb54TdjnjgMyFAROjq3oRi"
    "sYDammmYVjcdWgfo7NoAbTTkEMeF1iHYy0WDf/v+03imoxvJpIS1Oz+XCEGye5Ovq2ucD6x45fSbwnKbGdqTIDyW8A1NQuh611G9"
    "OsiVS3bR7DsfXDsl0owGnwehpcXwN9MJAJ9HoBkY4np2HYmy/yw6a6/idFqiJTth8wDl84YzGUXX/Pr3CMwvkIjJQa5oQMILGEKe"
    "xJeeM4eyWbvZct7dAQwAzc1kMq2srjzr4D/75eK34qkaCcCMPJFZk6yuU6Xuzt9cddaB/xm6sZuiwgHbB2GdYVbfPe7Au4obN50C"
    "wtpETa1iZsPYiXKRzJaZtZtISicWN+WersXfPXa/S1t5at+TQVWuapybykVjrYUcXdVIhhSEf//B0xX4utBD9muFEAgCD2WvjM+f"
    "fQFuuem3eODXq7E092fkf9KG7379KqQSKfQVeraAsDGMWFwgCCx+cNUabNzgw3EERpNlT4JUb1ega+vdf1xegXAbGiT2AAiPJXwt"
    "g4nZzIi5qlfrm2fk7j37oPvu6+RMRkz2NKMtlK7k/CbcD8J13w1fM2gLxjCs+DrddFNQMTAn2DNZgWqgL0TZ3wApRaVzUv88ZhBz"
    "FCx9cTyYOekDKLJNpHPM8oozD7ih1Nv1UKKqRg3nHg1TjmLCKxXedhRfAGZCW9TJZUchnGOWF84/8PGudW/N80vFB+JV1TKerJJs"
    "LQOsK2DlYa4/V2q4amY2Kh4Xydp6xdau8fv6Gr9zzH43Z1pZNU3hnsvMadlE7ZurXJWK2loDGk0pSWMYNTUu7vrNq1j56IaK5Tt4"
    "2AoS8H0ftTX1+N//uAdXXvwf+MDckzGtfi/U1tTjPbPn4qv/eDHu+NkjeN8xJ6Cv0DsshONxiQ3ry7j5P5+D6wpgtHVuCKpzkxdM"
    "m+6et/zl077RRO26FQ1yd35Gxha+bB1BlHSU7PT9b876zb2LOZ2WDIx7BaZxAnD/maUhiDEwLiC0fgWC4Gm86P9+LBYYDIza60JZ"
    "WMyZQ/SD/Fuw9i7EHMIgg4MEAg0wf4y/dloM2awZyyXmlIhgXNMCZmbyrficXyqtV05ccDjZD1yRs1Qu6aD0uUtO33d9Lg8R5fvu"
    "hNehUqYzu/CoN//5qL1O98vFz1itV6hYnJK105SbTAmpHApLNLANoctWKkVOPCESNbUqXlUtATxTLvRc3vXXN973neP2W5bLsZzK"
    "BVCGq3JlDIPEqKobIR4XeOmFXtxz5+tIVQ2/P8tgaBPg36/5JRYe/yEEOoC1BuGah2GtRaADHHTAIbj5+jswa5/9UPbLGFoDxBhG"
    "VZWDVY9txB//8DaSKTUqVzQAEJPq3OjvEdWyxhi+Ji6lcAX1FrT5h31+c98NA9KMpty8xQyi5mbD//zZFBinIjBhVbXBbh4AdH0F"
    "vDvNHs5VKlwBTGEROOJMg9ppGK9Zw2ElQHk9vMDHwJr4BIHAMJQ8DNV17yGA+fKxc0NPCQBvKzUpSjkac0vYMjMxM31r9sxffeOI"
    "+gWW+cRyX+8PtO+vZGs6hXQoVlUt3FSVcGIJwUCXNabDLxV/qn3/LIH1x35r9swrss1H+xlmMZXvx8AqV6mEehDAtMCzGG3bTGsZ"
    "sZjEHx56C5s2enAc2sIolVKip6cbn/nUefjAvAYEOoCjHAghQ9ObCEIIOMpBoAPU103Hd79+DcrlMkYqakYELL3vTWjNo2+ERSBr"
    "Ib2yMTV17k1/fO60v2uidr2K5zoRfEeGb7WjJBE29fn2lP1vv+8nq+bOdaZMmtFwasmE1yGmj4KSe8MY3rwtw2BIIeEF3WC+J3z/"
    "ju/9MoMYIGrOG8pmLX83XcvXf6GOAKZsuyYC78weLWWzFpkM4ZpbnoYxq+E6hEFbnWzgOAJWLhxrbk6p/ZrhUpNIEMUTUcrRuMEn"
    "xzI95Hr+tJPrNry+9jA3Xl2ly2VYG5iavWZ11O+LzoHBVWGRDYQ9PaeoxqvKFXOYKlQuGVz0T3/CpvUe1DAAFkKgUOxD/n/a8L5j"
    "PgDLdgv38jufGf5yoVjAovR7sWHTejjK2SJNiYgQBAaXX3UMjnpPHUpFPQYlK3ffalljvOerp8UcVdBmZY+x5x56x33PT8ZIZ06n"
    "d2x877OPwltvaRzmfAVx999QKg8sbhGWm/T8VjxvTkV9vcBNN+kdWWwM7EvNF5/7JSj6DLR5L4gkBL0A4AG87V9PN+W7d6ZoBn/t"
    "azGc9JbGn9VlSMYyKA45/rgrUSrfCffIvwM6FDqw/eM6DaB5+AIqUwrAzEz5PMTL7oZk2bGPCOW81wS+lsopa694YvbMA56Y0rml"
    "k1jpXE7OnpGmbBMZbOXByTFLAGgeKax/isF3rKtcDbR+U1UKjz6yAf9y5VNIJrd0BxMRAh2grrYeS3/9Z9TXTQcPaM47/OeG9aH/"
    "/qsfR/vy36KmqhZmSMiElISe7gCfPOdAfHHxoejuHl1u8ObnczesljVW8OVwsg1qHccpGr2sVOSPH3TffZ1ToabzDp3nxef8BPHY"
    "FwdVl+ov7Vj0L6Nrbr1yZyxfEIALPzcNyt6CmLMIxgK6MhVJCTgS8PVzKJvP0fd/tdOdjPiSzy6AomWDKncxLBwpEOhn6ZrbjhzL"
    "6zWl9mqIiHM5xnfPmtGbuff1LxDLx5O105y+Teu+8713Uo6iqOdxUL652QxcCDXn8yLdH3SRB9JpWEK4h7xbTCQMyodVrszyV06/"
    "uabWnb9xvRcIQWPjWmVAEGHNE12ht24r07kUCko5O/CcCDiOM2KQVX/a09NrulEsGkgxNuvw/mpZySrVXy1r7kmU7+z3IuzB8GVi"
    "tjMScafT82/uWN97QVN7u85NUvhyJqPgP3MClFTY7tnUCEBawM6HscBgN62ANgBZhy/6TBNcKeGZ1XTtrZ0c7ohsfaHekiFkAPjP"
    "3oZk8hT0FoNKelMYgWEChh8YxN3D4dh7+KJz3otsdt321szmTEZBP78AAhKB3gdMZQgRH/D8UHhOdABf/JkzweiBsAQrts/AiCug"
    "pP8y3PlOuWCJ/tSkbBP95fIlr19RCIITvnfm/v8v6nI0Ph6HES3ddNoOcrH0m8XD/E7YbnYKWcMMakODbKZ8f5WrT21a7+sxgy/C"
    "p1AbxptvFCEFDctKZoZSChs71+ONta/giEOPDl3QNLILmojgeR5eee1FOK47bJUsZoZUhA3rPBT6AlRVO2OzHxxCWBb7tElVq4N5"
    "mn1w+VMfPu0EnNAFzk4qCGcyEC0tYdLUcAAYM/gyWymEiEkpN5a97Kzb72vZvP6aZPDd7Obt6ahBXP0OjuOC7HaecWVMagCBxqCK"
    "UlSJJJbychBdDlcBnjkVwO+QTgts5TqEJSqzhi/89BeRip+C3pIPIncLVxEgUPYDJOMzUSx/n4AvcEdaYIuuDSOe70OIuS5gAGMG"
    "L14JlVAvJOHIu0AAWG73RYWSAPSw5zsl67hmm0gzMx19xn5X93W+nQaAbCOioKvRPX2UzuVkhlnlciwRNmTnsXiBiNO5nMy0ssox"
    "y62BfXLwN0NjWeVquGdSKkJvT4B1b5ehFGGk+jJKKBQKfWh7ZCmICHYrxeBMJSfqyadX46W/PY94LAHLdsTv7+sN8PbarX//zkJ4"
    "SLUsmyXYyVKoI5OByGZhicBhOP/g4xpD+BpHCBETQpeMWTzr9vtaKmlGNKkjnWMOg7gXXmARaAM/sNv92tpAMpYRaA0vsJDbaSzN"
    "ns0cZhN/EdYyaGsFb0jBCxiEs/jCz02nfN5s15gbeL7abJ0jfmDh7cD12Mb5Ttl0gUpQkAFQwFSzsCaRMswCbW0iS6TzQ4qc/LST"
    "67r+1oWy7NmpiTNuarjuXXW4/6F870AXNhAGd/V7NCbXOiSMolz+8unfjCflqKtcbWX8IvAtSpV2gVuDanVVNW78+Q/x8dPOxn6z"
    "DkSgA6gBpSfDVCSzOTjr2n+7KLSGt/H9vm82tzQcawlBsrsz0NU16gPLX/nIL3o79ZeBBSVwFpjA4guZhgaVzbbra08/YkFCqUs2"
    "dfedS+2vdOXSkM15mFVz5zrU3h6MFr5hpLMjA2s7e3Tw8Xfd8cCySqTzVOmjLEIrdhtBBzs47Dd/rrW07WcRRJS13PWFOqT8IxEY"
    "AmPkxD8CwRgLR1XBM3MA/BHNaQFsl6fhnfPd+oMrdnBCwdbOd0rn62UyGQG0IMr33TnwzgGosmdrM6veSFan4seS5Q8y2+NIiAM2"
    "vrHuUFYMhdhOfYdWZWxauwHvn93w1vufWPuajMdXWt97nGrijzQfSJsq8KB8HpMqTSmPDtqP+BjXFSgVNdPYTUBDnmVsE37MDEe5"
    "6OruxNcv+ix+/MM8ZkzfuzLJ29CXKQSkVLDW4vJrv47H//QI6mrrYbaxmN+e7x+tV0VrhgAdWz2NYkBLkZGdMDM409Cgsu3t+urT"
    "5syPKSyJOXKvmuqqpZkPzz69Od+x6an0bPfo/Gp/9PCFrnYcZdg+X9LBue96p6ZzEM08O7MUKApA7lgQBMGdCqc2ZQHMzEREFsj2"
    "/z2ygLdTA3vw/kvH2qOVSnzB6qCZiA6M1VTDag1rNLTvj35fkBmOG6uXjnOUUM6HtZDQBX/j9c923k/G/IKIHgJgMsyiBRPfNIOQ"
    "ZQYzvYv+ftkrH9mvfnrslM4NniZBY/6sEGG7oo/7reA/PfEoPvH5E/HPF2TRdNLpqKupBwgolYv40xOP4oYffw+PrX4YdTXbhm/F"
    "Sh11+tGIELJsE0kldWDXkXQbF+x//6YM04TtAw+Eb9zhB5mpvqsU+ClXHV9DZunNH5592tH5jk2vfOL082uU+vHOu50R7BVznZ5A"
    "r1xP3mlH3/nbTZVI56kWn2Iqr0oA9w5YziO9n9mCYMBgiG0/50RhASa0tPTAf/YVSFFb2YMZIQgCDCEI2pTA8jkAwOw878T5qm28"
    "b0cmFLu1852SAM7lWBKRuezu1z5FoPcR0SVRENb2LVrCgU3mX/6y9mgZd/8J4HPdRML1Cgba99j4nmGAKBz9YxIjYLVmv1ziSrCL"
    "EEpNd2LxzxkdfO5fn9n0kBDiX75B9FC2YplPaBoZgcFEzBnxu6cfOUdJ8UBVrTO/tzswYgzSj/rBqwOLmloXe8+KY8O6MhxHbX37"
    "zBhUp2qwbv1afOOSL2C/WQfi0HcfBSkkXn3jJbzy6ouw1my35Wu0RVW1g1n7JaADi7E08tmyjcWkYObOUiH4eMMR922cyHSkofAF"
    "qD4w1kgit+hrXRVT89/W/p0vfuK0u+pd5197tba8g/Dtj3TeKx5zerX+ySafvnH03b/tnZJpRl5AiMs6xBxZaSW4/fL1yF5cRwkI"
    "EnAdoLe4fRZtS4ukbFbzhecsgSOPge9b0EitUtnAdRQ8/3HED3t9u1ORBp6vNmEQ2Uhyldwhq4RZbu18pxyAMxkWzWnYq+5/c4Zm"
    "+V+xVPXMS25/7ffZJvpDLscyqoA10qIlJ6nf6l3zdotSzkVOPOGWerpR7NykGZAVV6uizRP1mE3Kgz7JaM3Fnk5LIIqlqk8F4dTr"
    "n9l0W6n7ra9eTLRxohdTROAMZyk7GxsffuKji2iaaa+qdt7T1zt2EO5PBZoxMw5jsF3PtLEGrhtHPJbAxk3r8eZbr/V7GBCPJ0FE"
    "22X5hveAUVfvoqrKgRmjCOjKIs86rgAJLvYVzaLGI347oQU5woCrLeBriUhyOMZVwTM2puTJK7Hx5AXBDHZICLMD29TMbCURxx0l"
    "O73ghlm33/tNAAjTYKZgjq/yAlDqfpSD6jDwaYeCJudCiBpYHmg5MwQRtHkK4LfBLEBifWihbqPFXzZrOJMRKHf8K4re5xCPHYyy"
    "H1RyjGmA7RsGQWjLsOKfd6hz0eDzjYFw/LBWNrOFFywHYUe2EizsyOc75TqX9E/OLXevzbupqr/Tftmy5ZetLL+/o+eA7qgK1jDw"
    "rbicL3zosekzDzjsllgqtajY1QWw1ZW6pxM2DpjZgJlS9dOEXy497xV6P3vhcQc+nmGe8Jxu3lz/+SPvqU6pdmau90rGkqBRewbC"
    "JgwOHnrgTfzHvz6DqmoHdgf69IZlKMN4FLu5D8b2ScowAvvU0/fFV//pSPT2BBBjUYiDwUKAU1VKdHf7f3/Su5f+bNWquc68easn"
    "ZO8zA4gWgK89/aiTXCHuIML0wFhDtOUiihi2BMP7iIQ8LbYvXAjo7WjtFDZUECKpJHoDvXi/2++7eUBN5z1uHuKLzvkNErFPoeyb"
    "zRB7pxDHP9E1t16/w59ZsWT54nPmQam74chZKAfYnBJAJBBzAMMa5eAC+v5tN+90IY7vnnMcYmrVoFQqhoWSAtq8Bvfwd41lo4wp"
    "ZQFnWltVton0JXe9+pVEbf3fFbo3aoApVTP9kEKP/+N8MzW3tLICELmih8D36j+9Oj9RVXOL47qHFTo3aQLkgFJrEyYikiBCoXOT"
    "dpOpw+LVdb+77i+vf+O7RD+ZeEs4b3Kclo2Uf7LtmdMWVdepBxxX1AeBtaOtAy0EwfMM5ry3DnX1LsolCym3v0FR2Ihh54wrRhh8"
    "9b7500JDZSyWXyF8TSwuVU93sPikdy/9WSs3qHk0cYFHHWlQy7oGkaR1mVRMTu8q+r4QYtjgHCaIJBTWcRkP+m9ikbttCFtmk1JK"
    "GubOniD48v6335/jhgY1Bfd7h4XeTrBEw3/uTyD6VCUp/Z3VIjPA9mTOZP4N+66VOH/7S1H2W7OUza7ib58xD7b6Sgg6A1JNhyBA"
    "mwIML4cfXEbfv+2x/tzhHTxfFx0dBoJOhlICgdboT9MlMJQAjH4aLS3Ma9c6mDVrxx6+bJandCnK/r3BzJLX3qviqUesCZJGa0FE"
    "xAydSFWrUqH7S987Y/+fRq7owdfsutWvzHOran8rlKz3Cr2aSEzKhRczG6mUdBNJFLo2Lb7wuANuHhgwNlHq7wH88IuLTqmpjT1U"
    "KmpjDATR6J4faxhV1Q5u+H4HWh96CzU1w3dDGttFBeD7FrP2S+LqHx4HqQhjkQLMjGCvvWPOurXl7EmHPNCyiuc682j1hEb99i8t"
    "fvixw6cznPviSry/6GtNW1l4ChDKMNhbxLcKYcusqxylLPPaQhCceeA7kc575OK/f6+bLzr3Q3DEQwgCHmBBMpQkaL0WffJI/OiW"
    "XvCO9wIeaNVyJj0N2jkarpIQ4gW67H9fG3gcO3/8Z9+LRPyjw1rwpfL36OrbMpzJKMpmx+Q+T4lCHMxMHXlQjlmSkD+TUlUbrfFO"
    "egjLwCtZ5SR+lLn3rXc3N4ct9fZk+DIztQB8dcfr01UilRNK1nt9kxe+/daw0dr6xYKNJatu/P7q109oJjL9OcMTpf4Weycd8uDv"
    "enuCxfGkklKSYR6li5HCmtCNH9oHritgd4HDUgiC71uc1DgT1TVhBawxgK+um+Y6G9d7N590yAMtrdyg5mH1hIOo3+L41r3PbdAs"
    "TvONWZl0lWLwiMdmwYhD4m0bWsI+LNSQxGXL0DPiMeUbXvl24M/d0+EbutryoVu27P8ZOuga1Ng+zM81iLmzkLILCeAwP3cH72c2"
    "G3ZpS6clZfOb6Kpb/0iZn7fSZf/7GjNoZ3sMM4OQz1u+6Jy9IcTJ8AKAhymladAeulY6xuxJnRKQamlrk/lmMk/d88YP4lV1x5aK"
    "vXrgPg4RURD4kEqlwPbWxTeucjryoMlecWk8lQcEAXCMc5ubTB3s9fVqEmLSbzkQkTBah+USE/G7bnjirb2bzxYTvqBqonbd2tqg"
    "Fr77gZt7e/SXU9VKEY2u+poQhGJB47j509Dwob3R2x1AqfE7TSEIpZLBwYdU4WNn7Y9iQY9679cyB/XTXdXT6f9swUH3L2bOiEa0"
    "m4kstjEUwpyBuOi+Jzt9Kxf5xqxMOjsH4TCfBLredVSvDnLlkl00+84H13I6Lfdo+KKSMpTJCFyf7wSwAo5kDE05IwBk/5kB2mbw"
    "1cjzA/dXuOJ0Wm7uDUzgnd6bzedEuFij8xF3q2GtGdRKUUkBHawFzOpBi409AcBhI/cmfdmSV06NJaq/USp0GTGMC0kIIcrFPp2q"
    "mX783vvMuiTfTKalDXJPfBj63bbf/+vay5N19aeUejqnBHw3P2RCCO2VrZtMzgzAv8xYKzryE79d0tRUsYTfff+N3V3+jfXT3VHH"
    "G5AglIoa5/79u3HAu1IoFPSYdCYaZoIMmz4I4LwLDocbEzB2dLUh2bKprXOd3u5gpeOIC5gzogXZHXYtjvt4ysKOFsIeW7gkMCPm"
    "ql6tb56Ru/fsg+67r3Nnra7dVBWQiTxoiwLnEl7AkOpkfOfsI5HN7lTv3oHAp3ze9PcG3ukxDBDWrGHOpF0QfwGBweCcBDZwFWDx"
    "O7ou3825nBzL8T2pATww5Ug5iV8Y7TPbd6xawuBNbCFIFXs36Xgieflld7/+oWwT6Yl2X+5qMbNoBux1f339CBWPX1Lq6bIATblr"
    "QELIck+3TtZPP6XmqbWfzTeT6W91OJFqRLtp5Qa18OAHvty5yb+5qkYp5p2HMBGgNaO2zsX//faRSFUpeGU7phDub79SLhucd8Hh"
    "mHNMHUpFM6oiHGzZJKuULBb0St9i0bz97i22IIvJ2vVoVBA2ZX4oeJOZuK/X11+f9Zt7F3M6LcM0o2xUha9fLZXAJw7uQ9nfMMgN"
    "3X9JHakg6QYCGB0dE++hzGQkZbMWvvgW4rF3I9AGNMT9HFiGxf+G1nJ+bFcsk/qGNkKAiANN/xVLpPbWgbc5+pTAMCygWQzydhlr"
    "hGWGku6NmaWvTstj6119djflAQrrYtPFbiLpsDF2vEopjvtiAhB+qcgW4uLMU+ymATvR95II3Ih2k+O0XHDQ/YsLveZ39dNdxZZ3"
    "GsJCEAp9GkfOrsVXvnkElENjBmEhCNYCpYJB87nvwmkf2xd9o0w7spZtPKmk79n1XtF89KSD7utkzkz6loM7C+EYCd4EH/nyq+v2"
    "6rjnxspzhu1pdbcniQjM6Zyka/LrYe0SxBwCBoXqS3iBQdz9MF90TjPl84Zz6QlbVFeCujRfcvYhkPK7g3oAh9aMhesQguAZxNf+"
    "kZlprL0dkxbAQ1OOir1dmioVUAQsCiaB91Q9j0XTHkXBJiAqz4IgIXyvaOOp6kPYFz/ek1zRGWbRTGSuf/LNo5xY4uxyb49lIjl1"
    "H2gSQbloEzW1R1Tjrc8QEecnwZglAq9Bnpkzoq9QPqe3J1hZVesoa3mnH06pCN3dAY5fMAOXX30Mauoc9PbqnS4X2V/mslw20Nri"
    "/3zjCJz7xYPR3T06+A6sclUuBh87+fCl63OclkRTwxKkLGwunZY7AmEGBAxYk333Dw+ZsyLz4dnTmvN5k0un98gtrq1q9powsY3o"
    "B/ADrwI0HgA1gjYMKX7EF52zN9I5OxpX9CgW9wRAMEBgcSMcVQPDQ8tuctgrVF5H2XaNfPOYH+ekBHCGWWSbmnRmyWvvjSeqrikX"
    "ujeHhAswyhzD/vF1OKX+cRxf8yTmVj09FMKy0NOpE6na9OV3v/7FPcgVLQAgYDovlkrF2BpLU7DYypApE0ZrtgZfyTHLNZOkuEGW"
    "YFuQxamzf7/R34RFXsk8WVXtyFFBWBJ6ewMcdmQNrv7X92H+B6ajUNAoFvVmoJKgYatWEYUvIWlzpHNPT4D9D0yi5Zpj8eGP7ovu"
    "rmBUVvXgKld6UcMRv318IqtcjWLixY5CGATha2tcKd5XE8PSaz76nvrmfN5wBnt0tsWWC5ysRTot6JpfPQOtb0MiJgYlrBMJaGvh"
    "qJkg8UsiYnR00C5vVXnj4jCV6KKzM0jEPoSyrwe1OgytX4Gy9ywKG2/jTEagOW/HfnabbA8IMzXnIdJpoOPetavcRNWx5WKvISIZ"
    "up0lHBHg8/vch72dTQg4rEj287dPxxveTMTJh0VYxVsph0GyZEzw3uzH9nlpwusMj/N1I/r/7X15fF1V1faz9t7nTsnN2Jl5hrYM"
    "vrSgRW2rYBFQHN5EFCdQQMEJEQGH7+aKgkyC+qovoCiivJg4gYCAaFuBQmkRBFpmECilbebhjufsvb4/zrntbZqkmXOT7Of3O02T"
    "3Jxhnb3Xs9faayC+5rXXorrDeUGFwntoN2+Aya8gmJmdUJjzuczii47c41+lkBu8495Gv1qWMQzHEQiFBP75j624567NeOn5buSy"
    "GsoRUIogA6Jl/yagNUN7DNc1IEHYa58Y3rFsNk75wJ4IhQUymRHu+ZZYlavhkm9RMQRqrKsT9U1N+vKTD68OCX1vSMrFadfzCP3n"
    "CTPYizlK5bVelzdyxSV3PdXu7wVbd/R2GSUg0MCMCz89GxF3I0CV0IZQnDfP0IiEJHL5G+my/zubG+skNsznsd5TZ4Bw/dmKzrnB"
    "5UtOOwsh5wa4WgO7GGgaIUciq1fQ939731jV9C455by7lCMPAqfUPog9Qs3IcQgMgiIXH5qxEmUiA48lCDztUpMKrlnuDL/FiUTn"
    "TBXyDVaJ2onGhCBxAgBsKKGF4/ZqWQf89anuDncFEVqdkAAPpTZk70kpCJ7HSKc9vPNds/GdK47C/7vsCHzoI3vjoEPiiFc4MMb/"
    "fTbtIZ8ziMYU9tynDCecNA9f//ZCXPaD/0L9x/cFAyMm36IqV2KnKleTiXwTfoTu9963cPYP3rfgGwC4rqnJJJYuVUOxhAmk0q7n"
    "haRcHBL63stPPry6sLdsqbdgBcOgvl7Q1TdvgTbfRsQRvfaCAYJENq8RC5/F3/joDYVo5sHsCTOD+jx2oxc4kRCoqxPbyTccugGu"
    "Z9A7xZHZQzQskcs3jSX5lpwFXKhg9e3bXz0hEqu6L59LabDvFpAw6DYxHF/9KN5d9Si6TQwyWHQaCERFFi9m9sZvt56IELnba9cY"
    "w168aobq7mhJXnrqHg1TtWtSoXbyVU9t/lasqvbSdHubVwqlJkfJAtaReKXMdHfef9ERc08oRU/GmFXLMn4/9EhUQilCJq3R0+Nh"
    "25YM0mkNEbid586Lorxc+TWlmZHNaHgej0ogVylWuRoy+SZhEu+ZX1MRorsro+rY9nT++gvveuZziQQEVi0VydWrvZFawn7jB2sJ"
    "FxGeomTS214fOp3z0LutJ8NDNKTg6ka09ZxLP/lzKyeWKjSs1qOV7sMAIbFUUtLP1eZvfrQBSibgagNm2qnrDLOBowiGX0EqvxgV"
    "8zvQkOSxSq0rGQJOJFgkG8Df++ubMzyop4holufmmYiEhEGPieKIshfx3zP/jhw7u+T5GwjERAZrOo/CXW3HoVykYQqlPIk8JxSR"
    "2WzqhEvfv+ffp2Kpyjpm2USkr3jyzd/HKio/nOnq7LPo/CRlYCPDYeHl8q+l8vqw5KI90qXYA7pAwg++/N6zyiucG7Jp7WnNcqQk"
    "XCBiZn8fWEqCUgJCBP5UBlzPwARuaBBGrc9vUOVKdXbkb1yyz91nr+SlankJFdoYLPkWk2vK1bl4SIbTrrnxwjs3nD0aJNzV5bwn"
    "ufrfHb3c3NObgDkoRnbJ6VVQeAxK7oecq9FbLzE0oiEJ13sB2nyRLvu/e/13t1QBy0yxW5oTSxVye8QRdhg51x/khf+HXZeSTT07"
    "Xb+hiHgv/sjBCKkfwXFWIJ0zvkOj2C3ODCH8nsKu9zb6/m1rh9vUYfIRcFGXo0i84r/T3e2aSEgBgyyHMSfUik/OvguOcKEDN/Ou"
    "E4IQFnnc3rIUj3UfhjKRgYGAYWNC4RgZz3t5qnZNCkpPyvKnt64NRWP/lUunRtwwoISejYWUACjjcf6wixfu8Vqp7uevXLlULV++"
    "2nvg5ZPOqap2/re70/X8sFAmBonRIGNm7NI72O+ONCpKk4nYAMTGMNfMCDudbfmb37bv3Z9mTghg7KyB8SDfAqky2C0PKaeYhBds"
    "rKPh7AlHlFSuMf9y8/rDF9/73KuBYrUkjKJORheetghRdR+AauQ9g94xEsweHOXLmc1NEObblLxt83YL9osnhrAl7uFg5zgo+Wfk"
    "XS4iT4NwSCCbfxAv6g9iPiQw39teN/qLXwyjovVCCPoalKz0A656W+LMEMIgpCRS+bPpyttu5MY6SfVjG2BYEgq6v5QjAsNjhajI"
    "4tQZqxEVWXisBlx8u6xwYs3D2DuyBVkOQ4CnfGrSdmtww+sVAPb33HxJLa5GvEokItaanUgkpkgeBAALSvT5+qqWVVHpqFjckcoh"
    "YmYDhgfmYdeSpsDCLT6GS77+PbAu3JOURNGYkvEKR9XODDvdXflHuzrc80q1ytVwyNefHOT05D0v5oizrjrpsBuSSZi6pqYhpyiB"
    "IVzNEKDDhHBmEICGRGLalsDdZawG+7p01W3rkc+vANCOkBLgXmVciRRcz8D1GCHnTGjxOH/r9Bv4kk8eQQDTj+/JUVOThtEMIaoh"
    "qAZCVkPIahDVQohqEOLU1KQp2ZT3Oyidvid/62MJVLU9gbBzKQxXIuvqAck3G5BvYqkaa/ItCSU9UJcjAMgZB3Wz/o7Dy15Ej45C"
    "7sboMSCEyEWHV4Gb3nw/csaBIg0GYap2TSoQ8OVPvlqtKPySUKpauy5P1gIc/TykCcXKhJdJveuCw+euLKVI6L5cbw0AJQlm/evv"
    "e1ee9TvAeCcxjgpHZU0oLOB5jFxWw3ONIZDBKFrIg7JwmRhgElLIcETACQloj5FOeWkS2ECEh8IR+cDmNvf+kw6+p2sy7W/ujnx7"
    "zR03Hnacnpx7875lCz+zYX4TL9gIqm/Cbi1hZjaOFALg9pwxJ1xy17OP2X3g/t7JUkXJ1R5fXL8YodC9IFQj7/Udp8LQkCQRcoCs"
    "awCsBZv7YbAKCrMh5G+hjdneMIGgEVISOe9hCFwEosVgLAOwDGGnAp6GH+kMgd7zi6EhSCCkCNn82XT5bTeOZrejkibg3aUc5TiE"
    "E6ofwfLqdUjr2PY8392hd1BWsStzKqYm7UTACL8oHFUzVQnYZFLLzz987qpSJuBe82u7xbjmtffUCJJHscE7GfSO8SDkoRAuCTwg"
    "WKxftMedr/VeUEwVy3dn3QsWgHGkkDnPfDW9eOMPASAZRDUPdJ5i8s26tOIb92xY11hXJ+ttXejBkvDtkGJu4A6Wu3CR7x0yIEiE"
    "FCAF4BnAdV2AnP50BBwl4EjAMJD3AMMaYEJf23Hb3d7kwXXPHW/yBfwmyhMGP+VouXfYHZuujcVrjkp1t3uFRgsMQpjyeDmzJ17J"
    "7DGk2U/B3yvSCIs8siZcnJrEkVi8THu5W8++fv07Njb55Q2nwn5wSBAZhhqVBq+lyGZCQLNxJpPOaeQ6ORPbaBmWGaJkG4B/BAfW"
    "vPaemnyej8pldxByNKZqQmEhhkvIvQlXSiHDESmLCTeX0xvyef0QCTzgqF0JFwCtXLlULls2i4EmM5XJN6SEzHjm7Ivv3nhjYvEO"
    "65W2k/BT7ZeffPgKQN8bc9TitOt5YIje5JtYulTVNzVN645Iu52/ydWev6/auI6/8sGjUR77JWKRFcjkfEu0uBCGP84lAEbeCxpR"
    "sYAQTr/6jUj4bmxdCLAS/jlpV6JmAGVhhbx+AV7uDLq88SF/gZAc13c4YRbSQClHxciPQN8yCCHh7hoxPcVSk5iZCMA1D78e0fHQ"
    "v5xw5FAvmzGYIkFYweRiKVWOvNx/nX/4vGeYWdAk81wwg5pQJ4oIeaf7H46FHIhmRBZuMeE2NDTxZHShjoh879p448qlS9XyPloK"
    "9j6vI8TivGYI2pl8k9O8HeGQ3lVRXi1/86MNEPISKBFCNm8A4qAZAvWr1ofLW+wHF8KREkIAWt+GttQX6Cd/bh2PgKuSIeCBUo52"
    "vcGRLb77q3A21VKTCq70K5588+5ovPK92e6pk4bEzKxCIfLyuW0pIQ9ILpzdMxW8FqNByGyA6Ui440G+fZ1fkV6piA7Oe947L/rr"
    "c+st+Q73nSUEGhqYiJgvqV8I6VwJJd4LEJB3/fxgsBixEeG7sv1KV44iKAm43tMAf50uvfWvvRcE04OA+0k5Gs97mGqpSYVCHFc/"
    "teX70arqi6ZaIY5wWVzmUj1rUofPfgcATMWSokMhZIDezuD/EkQOETaCsGa6EO5O8qoffDnJ4ZBvbxJOHH/IPEfSnG/d++y/LPmO"
    "wjsssjz52x8/AcQXwuBdCCsJVwOuDggUFOzl0oC8xWxAxNtd1koKOArwNMD8JBg/hMz/hpJNeX8RMLFpdeNOwH7K0XLvm39+7byK"
    "6ln/k+ps9WiCiMKw0eUVtTLV1dr0nffvWT+ZXdGFoKQfPPXm+2S07PZ8OsVTxgXN7EUrq2S6o+MHXz9y7tcmSQDWmBPyyjdOmVER"
    "EqGjZ96xeToQbrHSxoYmLtRfvvzkw6vDUt/rCLk4nff61CcjId+ic2wvsmGjncfGGva//+QR0PoTAJ8EEvMRCoKqtPGPgWJcpACU"
    "BAT5n/X0JhD9DaD/w7O5f2x3fU+g1TsuBLxLdwsCmhpZ1NeT7i/laIKU3E6pSYmVK1XD8uW695qo1ANRCi7ZxOOvVJWr2CtCyirt"
    "TZFIaDYmXBYXuXTP8gsnTwT0+BEyg1aumrqE21unFObi4788suqFFzPVrzyufudALs7D86Qg1Vs/jwb5FpNwQwJkyXcM3m9dnUTj"
    "jqA/bqyTeCb0X/BwHIB3gPlQAHvBcHkf3OVbyow3QXgGjIch5D9REVpHF93UvdPirb7JlEqhlHFXzo2NdXJj5Lr1oVjZUdl0txYk"
    "5MTJgsBsWCqHiWRG6bYjLjnlkJd7ZY9MGtQxy0bAXPXU1ltjlZWnZTo7Jr8bmtmoSJTcXOYV0jjiwiPnpBnAVKpiNlqENNWftfCc"
    "j95yyJlK0Omu5sNZozyfEtE3X2Pz+rNCuDlAOTuMpNEkX4txtIixShRKSO5E0IeGTwLRHX7br+0ePr9zkes+gBpvBV3QlNnFY9IE"
    "oKl0iHdMCZgZdP8Vx1fkOCvKIpJT2XLKl9cI8rr0+oNvTsbK419Kd7d7goTiCZYHgaCNNtFYXGSzmbVzt/35Awe2/V/eyzsMdKJw"
    "/2XZnu7lydKetAXL8Kqn3lwWipatzKdTkz4Smo3RZTW1MtXe2vD1I+YlC3vdVk1Nv4XGo78+tEY5+G1ZRKxwPUbeZRhmQLCRkkRP"
    "O/D0AwKdLQTlAMaABVnynbTvHSDU1QnM30bYOEtQU1OeL/rYOxGRq5HvRcBhRyKb+wdd/rt389lnO5j7HGPjLC5F0i2GGu2JQgT+"
    "c8PSymgZHg+LaGU2z1AyB5neTEwSb3mtoUr7leUVUALt4pn9/DFjWIYix4a7n3+OtKelMEQU4UyeuTzqUkbIUwE80NhYJ+vrSzPZ"
    "vp5IJ5jFhUSrrvj35lXReMXSbE/3pI2G9qOfw5Tt6moRef4J/HrXOml103QDNTQA7z2Ab6ssU8c3d7iuAEQhDQuahJcHYpXAkcsN"
    "Hr1bIpcBSwkTkpZ8J+1LBxhFe7Z+mxGj0F8VYd8tRpg7V1PyhkmxRTAm7kknoglwaqWgOAeRCwW3bkXHOiaASrCSLyHFBipaAakg"
    "gkUTMSCFgBA8KQpAFGokixAlAVo5yU0fHYlXqFR7y08uXLRHSyOzpGm49zud0dgISQT96K8POaOiXB7f0uHmBVGooFF26F7AzQHR"
    "OLD/UYafeVByOEwy7VrynUqEzELwbj8ziergj9n+IDNcTzNrwzsnTssyKsktVv+ehN/3rXjxxMbTLNhMjj3HeiJdxywvJFp15ZNv"
    "NpVV1dSl2ls9EmJS7QWzMSYUjcl0Z8fLFbHwtQlmUQcb+DLdUFcHZgY9+muc4WpmQv/eHCEANw/M2ov59QoSPV3m7Ivvs+RrUboY"
    "s/1B8jO2CIVOaYUDBsQGhBI7tt/TzveLHc8xeawGwCSYhRTu57I93a+EYmWKjZk05MXMLJRiMLPnZU8/54Cazh0eJovpgmBLy6y6"
    "7shKEB+ayzPx7nSWgS6LCTHnEO+Ci+/beOP11x/tWPK1mHYEbDGBxnxAVBcs3LvNy6Tq2Zi0ckJg5tInYT+fSkfKK2Q23XPuxUfu"
    "9Ugjs5yKhTcsBodwuStAcAaz+iq4Hxe8jR9JJCCqqx+z48bCErDF+CJJZBIrWV109D7rc9nUuU40JoQQxFy6ljAzM4h0ec0Mlelo"
    "v/7it+x1fWIlq3q77ztNF5K++zl34Mwuo+nVkCKmAbYhmMFCEOVdk+l4HZuTSZgNG2C9JhYli7HbAwaCzVSeVJvi/TwHpJh87s/k"
    "cvISzOpiopuv/PcboVBZ+U+Np5WXy2oSoqQio9kYQ0JStKJCpTpar7/wyLmfS6xcqZLLYMl3GmPVKsjly1d7D//qkNsjIToynWUj"
    "+tkHJrCORYTqyZhH79ny/GvMEEQ2bsBimhGwynqEMsSjISU8zZjMtZgMs4iFFNryelIWtEgSeYmVrL5+JN145eNvbHRi0aZoRdXc"
    "THenR4CY6DxhZmYw61A0pkDwct09X/jawtnXNzLLekDD7vtOayxbBp1IQDgx9wddPfhEPCb3605rl0CqKDaDmVlLKaTrMcOIC5JJ"
    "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"
    "YII=";

static std::vector<unsigned char> hud_b64_decode( const char *in )
{
    std::vector<unsigned char> out;
    unsigned int acc = 0;
    int bits = 0;
    for( ; *in; in++ ) {
        int v;
        const char c = *in;
        if( c >= 'A' && c <= 'Z' ) {
            v = c - 'A';
        } else if( c >= 'a' && c <= 'z' ) {
            v = c - 'a' + 26;
        } else if( c >= '0' && c <= '9' ) {
            v = c - '0' + 52;
        } else if( c == '+' ) {
            v = 62;
        } else if( c == '/' ) {
            v = 63;
        } else {
            continue; // padding or whitespace
        }
        acc = ( acc << 6 ) | static_cast<unsigned int>( v );
        bits += 6;
        if( bits >= 8 ) {
            bits -= 8;
            out.push_back( static_cast<unsigned char>( ( acc >> bits ) & 0xFF ) );
        }
    }
    return out;
}

static void hud_load_icons()
{
    if( hud_icons_tried ) {
        return;
    }
    hud_icons_tried = true;
    const std::vector<unsigned char> png = hud_b64_decode( hud_icons_b64 );
    if( png.empty() ) {
        return;
    }
    SDL_IOStream *io = SDL_IOFromConstMem( png.data(), png.size() );
    if( !io ) {
        return;
    }
    SDL_Surface *surface = IMG_Load_IO( io, true ); // closes the stream
    if( !surface ) {
        return; // no icons: the menu falls back to text only
    }
    SDL_Texture *texture = SDL_CreateTextureFromSurface( renderer.get(), surface );
    SDL_DestroySurface( surface );
    if( texture ) {
        SDL_SetTextureBlendMode( texture, SDL_BLENDMODE_BLEND );
        hud_icons.reset( texture );
    }
}

bool hud_active()
{
    return quick_shortcuts_enabled && touch_input_context.get_category() == "DEFAULTMODE" &&
           !SDL_TextInputActive( ::window.get() );
}

static bool hud_menu_visible()
{
    return hud_menu_target || hud_anim > 0.0f;
}

struct hud_metrics_t {
    float dp; // pixels per dp (1 dp is about 1/160 inch)
    float k; // user size scale
    float tscale; // text scale
    float line; // height of one text line
    float pad;
    float margin; // distance of the button from the screen corner
    float btn; // diameter of the round button
    float ih; // row height
};

static hud_metrics_t get_hud_metrics()
{
    hud_metrics_t m;
    m.dp = std::max( 1.0f, android_get_display_density() );
    m.k = hud_size_pct * 0.01f;
    // text is about 15 dp tall, in steps of half a size, so labels stay easy to read
    m.tscale = std::max( 1.0f, std::floor( 15.0f * m.dp * m.k / font->height * 2.0f + 0.5f ) / 2.0f );
    m.line = font->height * m.tscale;
    m.pad = std::floor( 6.0f * m.dp );
    m.margin = std::floor( 8.0f * m.dp );
    m.btn = std::floor( 40.0f * m.dp * m.k );
    m.ih = std::floor( std::max( 46.0f * m.dp * m.k, m.line + 16.0f * m.dp ) );
    return m;
}

static SDL_FRect hud_button_rect( const hud_metrics_t &m )
{
    SDL_FRect r = { m.margin, m.margin, m.btn, m.btn };
    return r;
}

static bool hud_button_hit( float x, float y, const hud_metrics_t &m )
{
    const SDL_FRect r = hud_button_rect( m );
    const float slack = std::floor( 6.0f * m.dp ); // a little bigger than what is drawn
    return x >= r.x - slack && x <= r.x + r.w + slack && y >= r.y - slack && y <= r.y + r.h + slack;
}

// the enabled actions, in order
static void hud_build_list( std::vector<int> &list )
{
    list.clear();
    for( size_t i = 0; i < hud_entries.size(); i++ ) {
        if( hud_entries[i].enabled ) {
            list.push_back( static_cast<int>( i ) );
        }
    }
}

static int hud_row_count( const std::vector<int> &list )
{
    return hud_view == 1 ? hud_setting_rows + static_cast<int>( hud_entries.size() ) :
           static_cast<int>( list.size() ) + 1; // + the "Customize..." row
}

struct hud_geo_t {
    float x;
    float y; // top of the fully open panel
    float w;
    float h;
    float hdr_h; // header (settings page only)
    float ih; // row height
    float list_y;
    float list_h;
};

static hud_geo_t get_hud_geo( const hud_metrics_t &m, int rows )
{
    hud_geo_t geo;
    geo.ih = m.ih;
    geo.hdr_h = hud_view == 1 ? geo.ih : 0.0f;
    geo.x = m.margin + m.btn + std::floor( 8.0f * m.dp );
    geo.y = m.margin;
    geo.w = std::min( WindowWidth - geo.x - m.margin, ( hud_view == 1 ? 340.0f : 230.0f ) * m.dp * m.k );
    const float avail = std::min( WindowHeight - geo.y - m.margin, 0.92f * WindowHeight );
    // only whole rows are shown, so nothing is ever cut in half and no clip rectangle is needed
    const int max_rows = std::max( 1, static_cast<int>( std::floor( ( avail - geo.hdr_h ) / geo.ih ) ) );
    const int shown = std::max( 1, std::min( rows, max_rows ) );
    geo.list_h = shown * geo.ih;
    geo.h = geo.hdr_h + geo.list_h;
    geo.list_y = geo.y + geo.hdr_h;
    return geo;
}

static SDL_FRect hud_back_rect( const hud_geo_t &geo ) // BACK in the settings header
{
    const float w = geo.hdr_h * 1.6f;
    SDL_FRect r = { geo.x + geo.w - w, geo.y, w, geo.hdr_h };
    return r;
}

static SDL_FRect hud_entry_btn_rect( const hud_geo_t &geo, float pad, int k ) // k: 0 ON/OFF, 1 up, 2 down
{
    const float bt = std::floor( geo.ih * 1.1f );
    SDL_FRect r = { geo.x + geo.w - pad - ( 3 - k ) * bt, 0.0f, bt, geo.ih };
    return r;
}

static SDL_FRect hud_stepper_rect( const hud_geo_t &geo, float pad, int k ) // k: 0 minus, 1 plus
{
    SDL_FRect r = { geo.x + geo.w - pad - ( 2 - k ) * geo.ih, 0.0f, geo.ih, geo.ih };
    return r;
}

// the list moves one whole row at a time
static float hud_scroll_px( const hud_geo_t &geo )
{
    return std::floor( hud_scroll / geo.ih + 0.5f ) * geo.ih;
}

static void hud_clamp_scroll()
{
    const hud_metrics_t m = get_hud_metrics();
    std::vector<int> list;
    hud_build_list( list );
    const hud_geo_t geo = get_hud_geo( m, hud_row_count( list ) );
    const float max_scroll = std::max( 0.0f, hud_row_count( list ) * geo.ih - geo.list_h );
    hud_scroll = std::max( 0.0f, std::min( hud_scroll, max_scroll ) );
}

static void hud_open_menu()
{
    hud_menu_target = true;
    hud_view = 0;
    hud_scroll = 0.0f;
    android_vibrate();
}

static void hud_close_menu()
{
    if( hud_view == 1 ) {
        hud_save();
    }
    hud_menu_target = false;
}

// run the real game action, through the player's own keybinding for it
static void hud_exec( int entry )
{
    const hud_def &d = hud_defs[hud_entries[entry].def];
    const int key = choose_best_key_for_action( action_ident( d.act ), "DEFAULTMODE" );
    if( key > 0 ) {
        last_input = input_event( key, input_event_t::keyboard );
    } else {
        android_vibrate(); // no key is bound to this action
    }
}

static std::string hud_key_label( const hud_def &d )
{
    const int key = choose_best_key_for_action( action_ident( d.act ), "DEFAULTMODE" );
    if( key <= 0 ) {
        return "";
    }
    const std::string name = inp_mngr.get_keyname( key, input_event_t::keyboard );
    return name.empty() ? "" : "[" + name + "]";
}

// advances the open/close animation; returns true while it is still moving
static bool hud_update( Uint64 ticks )
{
    const float target = hud_menu_target ? 1.0f : 0.0f;
    if( hud_anim == target ) {
        hud_anim_ticks = ticks;
        return false;
    }
    float dt = hud_anim_ticks == 0 ? 16.0f : static_cast<float>( ticks - hud_anim_ticks );
    dt = std::min( dt, 50.0f );
    hud_anim_ticks = ticks;
    const float step = dt / 140.0f;
    if( hud_anim < target ) {
        hud_anim = std::min( target, hud_anim + step );
    } else {
        hud_anim = std::max( target, hud_anim - step );
    }
    if( hud_anim == 0.0f && !hud_menu_target ) {
        hud_view = 0;
        hud_scroll = 0.0f;
    }
    return true;
}

// Does a touch starting here belong to the HUD? While the menu is open, every touch does.
static bool hud_touch_begins( float x, float y )
{
    hud_ensure_loaded();
    if( !hud_active() ) {
        if( hud_menu_visible() ) {
            hud_menu_target = false;
            hud_anim = 0.0f;
            hud_view = 0;
        }
        return false;
    }
    const hud_metrics_t m = get_hud_metrics();
    hud_press_button = hud_button_hit( x, y, m );
    hud_dragging = false;
    hud_down_in_list = false;
    hud_down_y = y;
    hud_last_y = y;
    if( hud_menu_visible() ) {
        std::vector<int> list;
        hud_build_list( list );
        const hud_geo_t geo = get_hud_geo( m, hud_row_count( list ) );
        hud_down_in_list = x >= geo.x && x <= geo.x + geo.w && y >= geo.list_y && y <= geo.y + geo.h;
        return true; // modal: the game underneath never sees this touch
    }
    return hud_press_button;
}

static void hud_on_motion( float x, float y )
{
    ( void )x;
    if( !hud_menu_visible() || !hud_down_in_list ) {
        return;
    }
    const float slop = 10.0f * std::max( 1.0f, android_get_display_density() );
    if( !hud_dragging && std::abs( y - hud_down_y ) > slop ) {
        hud_dragging = true;
        hud_last_y = y;
    }
    if( hud_dragging ) {
        hud_scroll -= y - hud_last_y;
        hud_last_y = y;
        hud_clamp_scroll();
    }
}

static void hud_step_value( int &value, int step, int lo, int hi )
{
    value = std::max( lo, std::min( hi, value + step ) );
}

static void hud_on_release()
{
    const hud_metrics_t m = get_hud_metrics();
    std::vector<int> list;
    hud_build_list( list );
    const float x = finger_curr_x;
    const float y = finger_curr_y;
    const bool on_button = hud_button_hit( x, y, m );

    if( !hud_menu_visible() ) {
        if( hud_press_button && on_button ) {
            hud_open_menu();
        }
        hud_press_button = false;
        return;
    }

    hud_press_button = false;
    if( hud_dragging ) {
        hud_dragging = false;
        return; // that was a scroll, not a tap
    }
    if( on_button ) {
        hud_close_menu(); // the button closes the menu again
        return;
    }
    const hud_geo_t geo = get_hud_geo( m, hud_row_count( list ) );
    const bool in_panel = x >= geo.x && x <= geo.x + geo.w && y >= geo.y && y <= geo.y + geo.h;
    if( !in_panel ) {
        hud_close_menu(); // tap outside closes the menu
        return;
    }
    if( y < geo.list_y ) {
        if( x >= hud_back_rect( geo ).x ) {
            hud_view = 0;
            hud_scroll = 0.0f;
            hud_save();
        }
        return;
    }
    const int rows = hud_row_count( list );
    const int r = static_cast<int>( std::floor( ( y - geo.list_y + hud_scroll_px( geo ) ) / geo.ih ) );
    if( r < 0 || r >= rows ) {
        return;
    }
    if( hud_view == 0 ) {
        if( r < static_cast<int>( list.size() ) ) {
            hud_exec( list[r] );
            hud_close_menu(); // close after selecting
        } else {
            hud_view = 1; // "Customize..."
            hud_scroll = 0.0f;
        }
        return;
    }
    // settings page
    const float pad = m.pad;
    const SDL_FRect minus = hud_stepper_rect( geo, pad, 0 );
    const bool on_minus = x >= minus.x && x < minus.x + minus.w;
    const bool on_plus = x >= minus.x + minus.w;
    bool changed = true;
    if( r == 0 ) {
        if( on_minus || on_plus ) {
            hud_step_value( hud_size_pct, on_plus ? 10 : -10, 70, 150 );
        } else {
            changed = false;
        }
    } else if( r == 1 ) {
        if( on_minus || on_plus ) {
            hud_step_value( hud_btn_opacity, on_plus ? 5 : -5, 20, 100 );
        } else {
            changed = false;
        }
    } else if( r == 2 ) {
        if( on_minus || on_plus ) {
            hud_step_value( hud_menu_opacity, on_plus ? 5 : -5, 30, 100 );
        } else {
            changed = false;
        }
    } else if( r == 3 ) {
        hud_set_defaults();
    } else {
        const int j = r - hud_setting_rows;
        int k = -1;
        for( int i = 0; i < 3; i++ ) {
            const SDL_FRect br = hud_entry_btn_rect( geo, pad, i );
            if( x >= br.x && x < br.x + br.w ) {
                k = i;
            }
        }
        if( k == 0 ) {
            hud_entries[j].enabled = !hud_entries[j].enabled;
        } else if( k == 1 && j > 0 ) {
            std::swap( hud_entries[j], hud_entries[j - 1] );
        } else if( k == 2 && j + 1 < static_cast<int>( hud_entries.size() ) ) {
            std::swap( hud_entries[j], hud_entries[j + 1] );
        } else {
            changed = false;
        }
    }
    if( changed ) {
        hud_save();
        android_vibrate();
        hud_clamp_scroll();
    }
}

// ---- drawing ----

static void draw_hud_text( const std::string &text, float x, float y, float max_w, float scale,
                           int align, float opacity = 1.0f )
{
    if( text.empty() ) {
        return;
    }
    const float full_w = font->width * utf8_width( text ) * scale;
    float s2 = scale;
    if( full_w > max_w && max_w > 0.0f ) {
        s2 = scale * max_w / full_w; // shrink to fit
    }
    const float w = font->width * utf8_width( text ) * s2;
    float px = x;
    if( align == 1 ) {
        px = x + ( max_w - w ) * 0.5f;
    } else if( align == 2 ) {
        px = x + max_w - w;
    }
    SDL_SetRenderScale( renderer.get(), s2, s2 );
    const int ix = static_cast<int>( px / s2 );
    const int iy = static_cast<int>( y / s2 );
    font->OutputChar( renderer, geometry, text, point( ix + 1, iy + 1 ), 0,
                      get_option<int>( "ANDROID_SHORTCUT_OPACITY_SHADOW" ) * 0.01f * opacity );
    font->OutputChar( renderer, geometry, text, point( ix, iy ),
                      get_option<int>( "ANDROID_SHORTCUT_COLOR" ),
                      get_option<int>( "ANDROID_SHORTCUT_OPACITY_FG" ) * 0.01f * opacity );
    SDL_SetRenderScale( renderer.get(), 1.0f, 1.0f );
}

static void hud_draw_icon( int col, int row, const SDL_FRect &dst, Uint8 cr, Uint8 cg, Uint8 cb,
                           Uint8 ca )
{
    if( !hud_icons ) {
        return;
    }
    const SDL_FRect src = { col * 96.0f, row * 96.0f, 96.0f, 96.0f };
    SDL_SetTextureColorMod( hud_icons.get(), cr, cg, cb );
    SDL_SetTextureAlphaMod( hud_icons.get(), ca );
    SDL_RenderTexture( renderer.get(), hud_icons.get(), &src, &dst );
}

static void hud_fill( const SDL_FRect &r, Uint8 cr, Uint8 cg, Uint8 cb, Uint8 ca )
{
    SDL_FRect rect = r;
    SetRenderDrawColor( renderer, cr, cg, cb, ca );
    RenderFillRect( renderer, &rect );
}

static void hud_outline( const SDL_FRect &r, float t, Uint8 cr, Uint8 cg, Uint8 cb, Uint8 ca )
{
    hud_fill( { r.x, r.y, r.w, t }, cr, cg, cb, ca );
    hud_fill( { r.x, r.y + r.h - t, r.w, t }, cr, cg, cb, ca );
    hud_fill( { r.x, r.y, t, r.h }, cr, cg, cb, ca );
    hud_fill( { r.x + r.w - t, r.y, t, r.h }, cr, cg, cb, ca );
}

static void hud_draw_menu( const hud_metrics_t &m, const hud_geo_t &geo, const std::vector<int> &list,
                           bool pressed )
{
    const float t = hud_anim;
    const float e = t * t * ( 3.0f - 2.0f * t ); // smooth in and out
    const float vis_h = geo.h * e;
    if( vis_h < 2.0f ) {
        return;
    }
    const Uint8 pa = static_cast<Uint8>( hud_menu_opacity * 2.55f );
    const float bd = std::max( 1.0f, std::floor( m.dp * 0.75f ) );
    const float pad = m.pad;
    const float line = m.line;
    const SDL_FRect panel = { geo.x, geo.y, geo.w, vis_h };

    SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
    hud_fill( panel, 10, 12, 16, pa );
    hud_outline( panel, bd, 110, 110, 110, 255 );
    SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );

    // everything below is anchored to the top of the fully open panel; rows appear as the panel grows
    const float vis_bottom = geo.y + vis_h;
    const float scroll_px = hud_scroll_px( geo );

    if( hud_view == 1 && geo.y + geo.hdr_h <= vis_bottom ) {
        const SDL_FRect br = hud_back_rect( geo );
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
        hud_fill( { geo.x, geo.y, geo.w, geo.hdr_h }, 0, 0, 0, pa );
        hud_outline( br, bd, 110, 110, 110, 255 );
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
        const float hy = geo.y + ( geo.hdr_h - line ) * 0.5f;
        draw_hud_text( "SETTINGS", geo.x + pad * 2.0f, hy, br.x - geo.x - pad * 3.0f, m.tscale, 0 );
        draw_hud_text( "BACK", br.x, hy, br.w, m.tscale, 1 );
    }

    const int rows = hud_row_count( list );
    const int down_row = is_hud_touch && !hud_dragging && hud_down_in_list && pressed ?
                         static_cast<int>( std::floor( ( hud_down_y - geo.list_y + scroll_px ) / geo.ih ) ) : -1;
    for( int r = 0; r < rows; r++ ) {
        const float ry = geo.list_y + r * geo.ih - scroll_px;
        if( ry < geo.list_y - 0.5f || ry + geo.ih > geo.list_y + geo.list_h + 0.5f || ry + geo.ih > vis_bottom + 0.5f ) {
            continue; // not fully visible
        }
        const float ty = ry + ( geo.ih - line ) * 0.5f;
        const SDL_FRect row = { geo.x + bd, ry, geo.w - 2.0f * bd, geo.ih };
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
        hud_fill( { row.x, ry + geo.ih - 1.0f, row.w, 1.0f }, 80, 80, 80, 255 );
        if( r == down_row ) {
            hud_fill( row, 255, 255, 255, 50 );
        }
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );

        const float ic = std::floor( geo.ih * 0.62f );
        const SDL_FRect icon = { geo.x + pad * 1.5f, ry + ( geo.ih - ic ) * 0.5f, ic, ic };
        const float text_x = icon.x + ic + pad * 1.5f;

        if( hud_view == 0 ) {
            if( r >= static_cast<int>( list.size() ) ) {
                draw_hud_text( "Customize...", text_x, ty, geo.x + geo.w - text_x - pad, m.tscale, 0, 0.8f );
                continue;
            }
            const hud_def &d = hud_defs[hud_entries[list[r]].def];
            hud_draw_icon( d.ic, d.ir, icon, 255, 255, 255, 255 );
            const std::string key = hud_key_label( d );
            const float kw = font->width * utf8_width( key ) * m.tscale * 0.8f;
            draw_hud_text( d.label, text_x, ty, geo.x + geo.w - text_x - kw - pad * 2.0f, m.tscale, 0 );
            draw_hud_text( key, geo.x + geo.w - pad - kw, ty, kw, m.tscale * 0.8f, 2, 0.7f );
            continue;
        }

        // settings rows
        if( r < 3 ) {
            static const char *names[3] = { "Button size", "Button opacity", "Menu opacity" };
            const int value = r == 0 ? hud_size_pct : ( r == 1 ? hud_btn_opacity : hud_menu_opacity );
            const SDL_FRect minus = hud_stepper_rect( geo, pad, 0 );
            const SDL_FRect plus = hud_stepper_rect( geo, pad, 1 );
            SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
            hud_outline( { minus.x, ry + 2.0f, minus.w, geo.ih - 4.0f }, bd, 140, 140, 140, 255 );
            hud_outline( { plus.x, ry + 2.0f, plus.w, geo.ih - 4.0f }, bd, 140, 140, 140, 255 );
            SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
            draw_hud_text( "-", minus.x, ty, minus.w, m.tscale, 1 );
            draw_hud_text( "+", plus.x, ty, plus.w, m.tscale, 1 );
            draw_hud_text( std::to_string( value ) + "%", minus.x - geo.ih * 1.4f, ty, geo.ih * 1.3f,
                           m.tscale, 2 );
            draw_hud_text( names[r], geo.x + pad * 2.0f, ty, minus.x - geo.ih * 1.5f - geo.x - pad * 2.0f,
                           m.tscale, 0 );
        } else if( r == 3 ) {
            draw_hud_text( "Reset to defaults", geo.x + pad * 2.0f, ty, geo.w - pad * 4.0f, m.tscale, 0 );
        } else {
            const hud_entry &en = hud_entries[r - hud_setting_rows];
            const hud_def &d = hud_defs[en.def];
            const float dim = en.enabled ? 1.0f : 0.45f;
            hud_draw_icon( d.ic, d.ir, icon, 255, 255, 255, en.enabled ? 255 : 110 );
            const SDL_FRect first = hud_entry_btn_rect( geo, pad, 0 );
            draw_hud_text( d.label, text_x, ty, first.x - text_x - pad, m.tscale, 0, dim );
            const char *texts[3] = { en.enabled ? "ON" : "OFF", "^", "v" };
            SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
            for( int k = 0; k < 3; k++ ) {
                SDL_FRect br = hud_entry_btn_rect( geo, pad, k );
                br.y = ry + 2.0f;
                br.h = geo.ih - 4.0f;
                hud_outline( br, bd, 140, 140, 140, 255 );
            }
            SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
            for( int k = 0; k < 3; k++ ) {
                const SDL_FRect br = hud_entry_btn_rect( geo, pad, k );
                draw_hud_text( texts[k], br.x, ty, br.w, m.tscale, 1 );
            }
        }
    }
}

void draw_hud()
{
    hud_ensure_loaded();
    if( !hud_active() ) {
        if( hud_menu_visible() ) {
            hud_menu_target = false;
            hud_anim = 0.0f;
            hud_view = 0;
        }
        return;
    }
    hud_load_icons();

    const hud_metrics_t m = get_hud_metrics();
    std::vector<int> list;
    hud_build_list( list );
    const bool pressed = is_hud_touch && hud_press_button && !hud_menu_visible();

    // the round button: "..." when closed, "X" when open
    const SDL_FRect r = hud_button_rect( m );
    const Uint8 alpha = static_cast<Uint8>( hud_btn_opacity * 2.55f );
    if( hud_icons ) {
        if( pressed ) {
            hud_draw_icon( hud_menu_target ? 3 : 2, 3, r, 150, 190, 255, alpha );
        } else {
            hud_draw_icon( hud_menu_target ? 3 : 2, 3, r, 255, 255, 255, alpha );
        }
    } else {
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_BLEND );
        hud_fill( r, 0, 0, 0, alpha );
        hud_outline( r, std::max( 1.0f, std::floor( m.dp * 0.75f ) ), pressed ? 150 : 255, pressed ? 190 : 255, 255,
                     255 );
        SetRenderDrawBlendMode( renderer, SDL_BLENDMODE_NONE );
        draw_hud_text( hud_menu_target ? "X" : "...", r.x, r.y + ( r.h - m.line ) * 0.5f, r.w, m.tscale, 1 );
    }

    if( hud_menu_visible() ) {
        const hud_geo_t geo = get_hud_geo( m, hud_row_count( list ) );
        hud_draw_menu( m, geo, list, true );
    }
}

bool android_is_hardware_keyboard_available()
{
    JNIEnv *env = static_cast<JNIEnv *>( SDL_GetAndroidJNIEnv() );
    jobject activity = static_cast<jobject>( SDL_GetAndroidActivity() );
    jclass clazz( env->GetObjectClass( activity ) );
    jmethodID method_id = env->GetMethodID( clazz, "isHardwareKeyboardAvailable", "()Z" );
    jboolean ans = env->CallBooleanMethod( activity, method_id );
    env->DeleteLocalRef( activity );
    env->DeleteLocalRef( clazz );
    return ans;
}

void android_vibrate()
{
    int vibration_ms = get_option<int>( "ANDROID_VIBRATION" );
    if( vibration_ms > 0 && !android_is_hardware_keyboard_available() ) {
        JNIEnv *env = static_cast<JNIEnv *>( SDL_GetAndroidJNIEnv() );
        jobject activity = static_cast<jobject>( SDL_GetAndroidActivity() );
        jclass clazz( env->GetObjectClass( activity ) );
        jmethodID method_id = env->GetMethodID( clazz, "vibrate", "(I)V" );
        env->CallVoidMethod( activity, method_id, vibration_ms );
        env->DeleteLocalRef( activity );
        env->DeleteLocalRef( clazz );
    }
}
#endif

//Check for any window messages (keypress, paint, mousemove, etc)
static void CheckMessages()
{
    SDL_Event ev;
    bool quit = false;
    bool text_refresh = false;
    bool is_repeat = false;
    if( HandleDPad() ) {
        return;
    }

#if defined(__ANDROID__)
    if( visible_display_frame_dirty ) {
        needupdate = true;
        visible_display_frame_dirty = false;
    }

    Uint64 ticks = SDL_GetTicks();

    // Force text input mode if hardware keyboard is available.
    if( android_is_hardware_keyboard_available() && !SDL_TextInputActive( ::window.get() ) ) {
        SDL_StartTextInput( ::window.get() );
    }

    // Make sure the SDL surface view is visible, otherwise the "Z" loading screen is visible.
    if( needs_sdl_surface_visibility_refresh ) {
        needs_sdl_surface_visibility_refresh = false;

        // Call Java show_sdl_surface()
        JNIEnv *env = static_cast<JNIEnv *>( SDL_GetAndroidJNIEnv() );
        jobject activity = static_cast<jobject>( SDL_GetAndroidActivity() );
        jclass clazz( env->GetObjectClass( activity ) );
        jmethodID method_id = env->GetMethodID( clazz, "show_sdl_surface", "()V" );
        env->CallVoidMethod( activity, method_id );
        env->DeleteLocalRef( activity );
        env->DeleteLocalRef( clazz );
    }

    // Copy the current input context
    if( !input_context::input_context_stack.empty() ) {
        input_context *new_input_context = *--input_context::input_context_stack.end();
        if( new_input_context && *new_input_context != touch_input_context ) {

            // If we were in an allow_text_entry input context, and text input is still active, and we're auto-managing keyboard, hide it.
            if( touch_input_context.allow_text_entry &&
                !new_input_context->allow_text_entry &&
                !is_string_input( *new_input_context ) &&
                SDL_TextInputActive( ::window.get() ) &&
                get_option<bool>( "ANDROID_AUTO_KEYBOARD" ) ) {
                SDL_StopTextInput( ::window.get() );
            }

            touch_input_context = *new_input_context;
            needupdate = true;
        }
    }

    bool is_default_mode = touch_input_context.get_category() == "DEFAULTMODE";
    quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name(
                                 touch_input_context.get_category() )];

    // Don't do this logic if we already need an update, otherwise we're likely to overload the game with too much input on hold repeat events
    if( !needupdate ) {

        // Check action weightings and auto-add any immediate-surrounding actions as quick shortcuts
        // This code is based heavily off action.cpp handle_action_menu() which puts common shortcuts at the top
        if( is_default_mode && get_option<bool>( "ANDROID_SHORTCUT_AUTOADD" ) ) {
            static int last_moves_since_last_save = -1;
            if( last_moves_since_last_save != g->get_moves_since_last_save() ) {
                last_moves_since_last_save = g->get_moves_since_last_save();

                // Actions to add
                std::set<action_id> actions;

                // Actions to remove - we only want to remove things that we're 100% sure won't be useful to players otherwise
                std::set<action_id> actions_remove;

                // Check if we're in a potential combat situation, if so, sort a few actions to the top.
                if( !g->u.get_hostile_creatures( g_max_view_distance ).empty() ) {
                    // Only prioritize movement options if we're not driving.
                    if( !g->u.controlling_vehicle ) {
                        actions.insert( ACTION_CYCLE_MOVE );
                    }
                    // Only prioritize fire weapon options if we're wielding a ranged weapon.
                    if( g->u.primary_weapon().is_gun() ||
                        g->u.primary_weapon().has_flag( STATIC( flag_id( "REACH_ATTACK" ) ) ) ) {
                        actions.insert( ACTION_FIRE );
                    }
                }

                // If we're already running, make it simple to toggle running to off.
                if( g->u.movement_mode_is( CMM_RUN ) ) {
                    actions.insert( ACTION_TOGGLE_RUN );
                }
                // If we're already crouching, make it simple to toggle crouching to off.
                if( g->u.movement_mode_is( CMM_CROUCH ) ) {
                    actions.insert( ACTION_TOGGLE_CROUCH );
                }
                // If we're already prone, make it simple to toggle prone to off.
                if( g->u.movement_mode_is( CMM_PRONE ) ) {
                    actions.insert( ACTION_TOGGLE_PRONE );
                }

                // We're not already running or in combat, so remove cycle walk/run
                if( std::find( actions.begin(), actions.end(), ACTION_CYCLE_MOVE ) == actions.end() ) {
                    actions_remove.insert( ACTION_CYCLE_MOVE );
                }

                map &here = get_map();
                // Check if we can perform one of our actions on nearby terrain. If so,
                // display that action at the top of the list.
                for( int dx = -1; dx <= 1; dx++ ) {
                    for( int dy = -1; dy <= 1; dy++ ) {
                        int x = g->u.bub_pos().x() + dx;
                        int y = g->u.bub_pos().y() + dy;
                        int z = g->u.bub_pos().z();
                        const tripoint_bub_ms pos( x, y, z );

                        // Check if we're near a vehicle, if so, vehicle controls should be top.
                        {
                            const optional_vpart_position vp = here.veh_at( pos );
                            vehicle *const veh = veh_pointer_or_null( vp );
                            if( veh ) {
                                const int veh_part = vp ? vp->part_index() : -1;
                                if( veh->part_with_feature( veh_part, "CONTROLS", true ) >= 0 ) {
                                    actions.insert( ACTION_CONTROL_VEHICLE );
                                }
                                const int openablepart = veh->part_with_feature( veh_part, "OPENABLE", true );
                                if( openablepart >= 0 && veh->is_open( openablepart ) && ( dx != 0 ||
                                        dy != 0 ) ) { // an open door adjacent to us
                                    actions.insert( ACTION_CLOSE );
                                }
                                const int curtainpart = veh->part_with_feature( veh_part, "CURTAIN", true );
                                if( curtainpart >= 0 && veh->is_open( curtainpart ) && ( dx != 0 || dy != 0 ) ) {
                                    actions.insert( ACTION_CLOSE );
                                }
                                const int cargopart = veh->part_with_feature( veh_part, "CARGO", true );
                                if( cargopart >= 0 && ( !veh->get_items( cargopart ).empty() ) ) {
                                    actions.insert( ACTION_PICKUP );
                                }
                                if( g->u.controlling_vehicle && veh->has_sufficient_lift() ) {
                                    actions.insert( ACTION_MOVE_UP );
                                    actions.insert( ACTION_MOVE_DOWN );
                                }
                            }
                        }

                        if( dx != 0 || dy != 0 ) {
                            // Check for actions that work on nearby tiles
                            //if( can_interact_at( ACTION_OPEN, pos ) ) {
                            // don't bother with open since user can just walk into target
                            //}
                            if( can_interact_at( ACTION_CLOSE, pos ) ) {
                                actions.insert( ACTION_CLOSE );
                            }
                            if( can_interact_at( ACTION_EXAMINE, pos ) ) {
                                actions.insert( ACTION_EXAMINE );
                            }
                        } else {
                            // Check for actions that work on own tile only
                            if( can_interact_at( ACTION_BUTCHER, pos ) ) {
                                actions.insert( ACTION_BUTCHER );
                            } else {
                                actions_remove.insert( ACTION_BUTCHER );
                            }

                            if( can_interact_at( ACTION_MOVE_UP, pos ) ) {
                                actions.insert( ACTION_MOVE_UP );
                            } else {
                                actions_remove.insert( ACTION_MOVE_UP );
                            }

                            if( can_interact_at( ACTION_MOVE_DOWN, pos ) ) {
                                actions.insert( ACTION_MOVE_DOWN );
                            } else {
                                actions_remove.insert( ACTION_MOVE_DOWN );
                            }
                        }

                        // Check for actions that work on nearby tiles and own tile
                        if( can_interact_at( ACTION_PICKUP, pos ) ) {
                            actions.insert( ACTION_PICKUP );
                        }
                    }
                }

                // We're not near a vehicle, so remove control vehicle
                if( std::find( actions.begin(), actions.end(), ACTION_CONTROL_VEHICLE ) == actions.end() ) {
                    actions_remove.insert( ACTION_CONTROL_VEHICLE );
                }

                // We're not able to close anything nearby, so remove it
                if( std::find( actions.begin(), actions.end(), ACTION_CLOSE ) == actions.end() ) {
                    actions_remove.insert( ACTION_CLOSE );
                }

                // We're not able to examine anything nearby, so remove it
                if( std::find( actions.begin(), actions.end(), ACTION_EXAMINE ) == actions.end() ) {
                    actions_remove.insert( ACTION_EXAMINE );
                }

                // We're not able to pickup anything nearby, so remove it
                if( std::find( actions.begin(), actions.end(), ACTION_PICKUP ) == actions.end() ) {
                    actions_remove.insert( ACTION_PICKUP );
                }

                // Check if we can't move because of safe mode - if so, add ability to ignore
                if( g && !g->check_safe_mode_allowed( false ) ) {
                    actions.insert( ACTION_IGNORE_ENEMY );
                    actions.insert( ACTION_TOGGLE_SAFEMODE );
                } else {
                    actions_remove.insert( ACTION_IGNORE_ENEMY );
                    actions_remove.insert( ACTION_TOGGLE_SAFEMODE );
                }

                // Check if we're significantly hungry or thirsty - if so, add eat
                if( g->u.max_stored_kcal() - g->u.get_stored_kcal() > 1000 ||
                    g->u.get_thirst() > thirst_levels::thirsty ) {
                    actions.insert( ACTION_EAT );
                }

                // Check if we're dead tired - if so, add sleep
                if( g->u.get_fatigue() > fatigue_levels::dead_tired ) {
                    actions.insert( ACTION_SLEEP );
                }

                for( const auto &action : actions ) {
                    if( add_best_key_for_action_to_quick_shortcuts( action, touch_input_context.get_category(),
                            !get_option<bool>( "ANDROID_SHORTCUT_AUTOADD_FRONT" ) ) ) {
                        needupdate = true;
                    }
                }

                size_t old_size = qsl.size();
                for( const auto &action_remove : actions_remove ) {
                    remove_action_from_quick_shortcuts( action_remove, touch_input_context.get_category() );
                }
                if( qsl.size() != old_size ) {
                    needupdate = true;
                }
            }
        }

        if( remove_expired_actions_from_quick_shortcuts( touch_input_context.get_category() ) ) {
            needupdate = true;
        }

        // Toggle quick shortcuts on/off
        if( ac_back_down_time > 0 &&
            ticks - ac_back_down_time > static_cast<uint32_t>
            ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
            if( !quick_shortcuts_toggle_handled ) {
                quick_shortcuts_enabled = !quick_shortcuts_enabled;
                quick_shortcuts_toggle_handled = true;
                refresh_display();

                // Display an Android toast message
                {
                    JNIEnv *env = static_cast<JNIEnv *>( SDL_GetAndroidJNIEnv() );
                    jobject activity = static_cast<jobject>( SDL_GetAndroidActivity() );
                    jclass clazz( env->GetObjectClass( activity ) );
                    jstring toast_message = env->NewStringUTF( quick_shortcuts_enabled ? "Shortcuts visible" :
                                            "Shortcuts hidden" );
                    jmethodID method_id = env->GetMethodID( clazz, "toast", "(Ljava/lang/String;)V" );
                    env->CallVoidMethod( activity, method_id, toast_message );
                    env->DeleteLocalRef( activity );
                    env->DeleteLocalRef( clazz );
                }
            }
        }

        // Handle repeating inputs from touch + holds
        if( !is_quick_shortcut_touch && !is_hud_touch && !is_two_finger_touch && finger_down_time > 0 &&
            ticks - finger_down_time > static_cast<uint32_t>
            ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
            if( ticks - finger_repeat_time > finger_repeat_delay ) {
                handle_finger_input( ticks );
                finger_repeat_time = ticks;
                // Prevent repeating inputs on the next call to this function if there is a fingerup event
                while( SDL_PollEvent( &ev ) ) {
                    if( ev.type == SDL_EVENT_FINGER_UP ) {
                        second_finger_down_x = second_finger_curr_x = finger_down_x = finger_curr_x = -1.0f;
                        second_finger_down_y = second_finger_curr_y = finger_down_y = finger_curr_y = -1.0f;
                        is_two_finger_touch = false;
                        finger_down_time = 0;
                        finger_repeat_time = 0;
                        // let the next call decide if needupdate should be true
                        break;
                    }
                }
                return;
            }
        }

        // If we received a first tap and not another one within a certain period, this was a single tap, so trigger the input event
        if( !is_quick_shortcut_touch && !is_hud_touch && !is_two_finger_touch && last_tap_time > 0 &&
            ticks - last_tap_time >= static_cast<uint32_t>
            ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
            // Single tap
            last_tap_time = ticks;
            last_input = input_event( is_default_mode ? get_key_event_from_string(
                                          get_option<std::string>( "ANDROID_TAP_KEY" ) ) : '\n', input_event_t::keyboard );
            last_tap_time = 0;
            return;
        }

        // advance the action menu open/close animation
        if( hud_update( ticks ) ) {
            needupdate = true;
        }

        // ensure hint text pops up even if player doesn't move finger to trigger a FINGERMOTION event
        if( is_quick_shortcut_touch && finger_down_time > 0 &&
            ticks - finger_down_time > static_cast<uint32_t>
            ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
            needupdate = true;
        }
    }
#endif

    last_input = input_event();

    std::optional<point> resize_dims;
    bool render_target_reset = false;

    while( SDL_PollEvent( &ev ) ) {
        switch( ev.type ) {
#if defined(__ANDROID__)
            // SDL will send a focus lost event whenever the app loses focus (eg. lock screen, switch app focus etc.)
            // If we detect it and the game seems in a saveable state, try and do a quicksave. This is a bit dodgy
            // as the player could be ANYWHERE doing ANYTHING (a sub-menu, interacting with an NPC/computer etc.)
            // but it seems to work so far, and the alternative is the player losing their progress as the app is likely
            // to be destroyed pretty quickly when it goes out of focus due to memory usage.
            case SDL_EVENT_WINDOW_FOCUS_LOST:
                if( world_generator &&
                    world_generator->active_world &&
                    g && g->uquit == QUIT_NO &&
                    get_option<bool>( "ANDROID_QUICKSAVE" ) &&
                    !std::uncaught_exceptions() ) {
                    g->quicksave();
                }
                break;
            // SDL sends a pixel size changed event whenever the screen rotates orientation
            case SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED:
                WindowWidth = ev.window.data1;
                WindowHeight = ev.window.data2;
                SDL_Delay( 500 );
                SDL_GetWindowSurface( window.get() );
                refresh_display();
                needupdate = true;
                break;
#endif
            case SDL_EVENT_WINDOW_SHOWN:
            case SDL_EVENT_WINDOW_MINIMIZED:
            case SDL_EVENT_WINDOW_FOCUS_GAINED:
                break;
            case SDL_EVENT_WINDOW_EXPOSED:
                needupdate = true;
                break;
            case SDL_EVENT_WINDOW_RESTORED:
#if defined(__ANDROID__)
                needs_sdl_surface_visibility_refresh = true;
                if( android_is_hardware_keyboard_available() ) {
                    SDL_StopTextInput( ::window.get() );
                    SDL_StartTextInput( ::window.get() );
                }
#endif
                break;
            case SDL_EVENT_WINDOW_RESIZED:
                resize_dims = point( ev.window.data1, ev.window.data2 );
                break;
            case SDL_EVENT_RENDER_TARGETS_RESET:
                render_target_reset = true;
                break;
            case SDL_EVENT_KEY_DOWN: {
#if defined(__ANDROID__)
                // Toggle virtual keyboard with Android back button. For some reason I get double inputs, so ignore everything once it's already down.
                if( ev.key.key == SDLK_AC_BACK && ac_back_down_time == 0 ) {
                    ac_back_down_time = ticks;
                    quick_shortcuts_toggle_handled = false;
                }
#endif
                is_repeat = ev.key.repeat;
                //hide mouse cursor on keyboard input
                if( get_option<std::string>( "HIDE_CURSOR" ) != "show" && SDL_CursorVisible() ) {
                    SDL_HideCursor();
                }
                const int lc = sdl_keysym_to_curses( ev.key.key, ev.key.mod );
                if( lc <= 0 ) {
                    if( ev.key.key >= SDLK_KP_1 && ev.key.key <= SDLK_KP_0 ) {
                        last_input = input_event( ev.key.key - SDLK_KP_1 + NUMPAD_1, input_event_t::keyboard );
                    } else {
                        // a key we don't know in curses and won't handle.
                        break;
                    }
                } else if( add_alt_code( lc ) ) {
                    // key was handled
                } else {
                    last_input = input_event( lc, input_event_t::keyboard );
#if defined(__ANDROID__)
                    if( !android_is_hardware_keyboard_available() ) {
                        if( !is_string_input( touch_input_context ) && !touch_input_context.allow_text_entry ) {
                            if( get_option<bool>( "ANDROID_AUTO_KEYBOARD" ) ) {
                                SDL_StopTextInput( ::window.get() );
                            }

                            // add a quick shortcut
                            if( !last_input.text.empty() || !inp_mngr.get_keyname( lc, input_event_t::keyboard ).empty() ) {
                                qsl.remove( last_input );
                                add_quick_shortcut( qsl, last_input, false, true );
                                refresh_display();
                            }
                        } else if( lc == '\n' || lc == KEY_ESCAPE ) {
                            if( get_option<bool>( "ANDROID_AUTO_KEYBOARD" ) ) {
                                SDL_StopTextInput( ::window.get() );
                            }
                        }
                    }
#endif
                }
            }
            break;
            case SDL_EVENT_KEY_UP: {
#if defined(__ANDROID__)
                // Toggle virtual keyboard with Android back button
                if( ev.key.key == SDLK_AC_BACK ) {
                    if( ticks - ac_back_down_time <= static_cast<uint32_t>
                        ( get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
                        if( SDL_TextInputActive( ::window.get() ) ) {
                            SDL_StopTextInput( ::window.get() );
                        } else {
                            SDL_StartTextInput( ::window.get() );
                        }
                    }
                    ac_back_down_time = 0;
                }
#endif
                is_repeat = ev.key.repeat;
                if( ev.key.key == SDLK_LALT || ev.key.key == SDLK_RALT ) {
                    int code = end_alt_code();
                    if( code ) {
                        last_input = input_event( code, input_event_t::keyboard );
                        last_input.text = utf32_to_utf8( code );
                    }
                }
            }
            break;
            case SDL_EVENT_TEXT_INPUT:
                if( !add_alt_code( *ev.text.text ) ) {
                    if( strlen( ev.text.text ) > 0 ) {
                        const unsigned lc = UTF8_getch( ev.text.text );
                        last_input = input_event( lc, input_event_t::keyboard );
#if defined(SDL_PLATFORM_ANDROID)
                        if( !android_is_hardware_keyboard_available() ) {
                            if( !is_string_input( touch_input_context ) && !touch_input_context.allow_text_entry ) {
                                if( get_option<bool>( "ANDROID_AUTO_KEYBOARD" ) ) {
                                    SDL_StopTextInput( ::window.get() );
                                }

                                quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name(
                                                             touch_input_context.get_category() )];
                                qsl.remove( last_input );
                                add_quick_shortcut( qsl, last_input, false, true );
                                refresh_display();
                            } else if( lc == '\n' || lc == KEY_ESCAPE ) {
                                if( get_option<bool>( "ANDROID_AUTO_KEYBOARD" ) ) {
                                    SDL_StopTextInput( ::window.get() );
                                }
                            }
                        }
#endif
                    } else {
                        // no key pressed in this event
                        last_input = input_event();
                        last_input.type = input_event_t::keyboard;
                    }
                    last_input.text = ev.text.text;
                    text_refresh = true;
                }
                break;
            case SDL_EVENT_TEXT_EDITING: {
                if( strlen( ev.edit.text ) > 0 ) {
                    const unsigned lc = UTF8_getch( ev.edit.text );
                    last_input = input_event( lc, input_event_t::keyboard );
                } else {
                    // no key pressed in this event
                    last_input = input_event();
                    last_input.type = input_event_t::keyboard;
                }
                last_input.edit = ev.edit.text;
                last_input.edit_refresh = true;
                text_refresh = true;
            }
            break;
            case SDL_EVENT_JOYSTICK_BUTTON_DOWN:
                last_input = input_event( ev.jbutton.button, input_event_t::keyboard );
                break;
            case SDL_EVENT_JOYSTICK_AXIS_MOTION:
                // on gamepads, the axes are the analog sticks
                // TODO: somehow get the "digipad" values from the axes
                break;
            case SDL_EVENT_MOUSE_MOTION:
                if( get_option<std::string>( "HIDE_CURSOR" ) == "show" ||
                    get_option<std::string>( "HIDE_CURSOR" ) == "hidekb" ) {
                    if( !SDL_CursorVisible() ) {
                        SDL_ShowCursor();
                    }

                    // Only monitor motion when cursor is visible
                    last_input = input_event( MOUSE_MOVE, input_event_t::mouse );
                }
                break;

            case SDL_EVENT_MOUSE_BUTTON_UP:
                switch( ev.button.button ) {
                    case SDL_BUTTON_LEFT:
                        last_input = input_event( MOUSE_BUTTON_LEFT, input_event_t::mouse );
                        break;
                    case SDL_BUTTON_RIGHT:
                        last_input = input_event( MOUSE_BUTTON_RIGHT, input_event_t::mouse );
                        break;
                }
                break;

            case SDL_EVENT_MOUSE_WHEEL:
                if( ev.wheel.y > 0 ) {
                    last_input = input_event( SCROLLWHEEL_UP, input_event_t::mouse );
                } else if( ev.wheel.y < 0 ) {
                    last_input = input_event( SCROLLWHEEL_DOWN, input_event_t::mouse );
                }
                break;

#if defined(__ANDROID__)
            case SDL_EVENT_FINGER_MOTION:
                if( ev.tfinger.fingerID == 1 ) {
                    if( !is_quick_shortcut_touch ) {
                        update_finger_repeat_delay();
                    }
                    needupdate = true; // ensure virtual joystick and quick shortcuts redraw as we interact
                    finger_curr_x = ev.tfinger.x * WindowWidth;
                    finger_curr_y = ev.tfinger.y * WindowHeight;

                    if( is_hud_touch ) {
                        hud_on_motion( finger_curr_x, finger_curr_y );
                    }

                    if( get_option<bool>( "ANDROID_VIRTUAL_JOYSTICK_FOLLOW" ) && !is_two_finger_touch ) {
                        // If we've moved too far from joystick center, offset joystick center automatically
                        float delta_x = finger_curr_x - finger_down_x;
                        float delta_y = finger_curr_y - finger_down_y;
                        float dist = std::sqrt( delta_x * delta_x + delta_y * delta_y );
                        float max_dist = ( get_option<float>( "ANDROID_DEADZONE_RANGE" ) +
                                           get_option<float>( "ANDROID_REPEAT_DELAY_RANGE" ) ) * std::max( WindowWidth, WindowHeight );
                        if( dist > max_dist ) {
                            float delta_ratio = ( dist / max_dist ) - 1.0f;
                            finger_down_x += delta_x * delta_ratio;
                            finger_down_y += delta_y * delta_ratio;
                        }
                    }

                } else if( ev.tfinger.fingerID == 2 ) {
                    second_finger_curr_x = ev.tfinger.x * WindowWidth;
                    second_finger_curr_y = ev.tfinger.y * WindowHeight;
                }
                break;
            case SDL_EVENT_FINGER_DOWN:
                if( ev.tfinger.fingerID == 1 ) {
                    finger_down_x = finger_curr_x = ev.tfinger.x * WindowWidth;
                    finger_down_y = finger_curr_y = ev.tfinger.y * WindowHeight;
                    finger_down_time = ticks;
                    finger_repeat_time = 0;
                    is_hud_touch = hud_touch_begins( finger_down_x, finger_down_y );
                    is_quick_shortcut_touch = !is_hud_touch && get_quick_shortcut_under_finger() != nullptr;
                    if( !is_quick_shortcut_touch && !is_hud_touch ) {
                        update_finger_repeat_delay();
                    }
                    needupdate = true; // ensure virtual joystick and quick shortcuts redraw as we interact
                } else if( ev.tfinger.fingerID == 2 ) {
                    if( !is_quick_shortcut_touch && !is_hud_touch ) {
                        second_finger_down_x = second_finger_curr_x = ev.tfinger.x * WindowWidth;
                        second_finger_down_y = second_finger_curr_y = ev.tfinger.y * WindowHeight;
                        is_two_finger_touch = true;
                    }
                }
                break;
            case SDL_EVENT_FINGER_UP:
                if( ev.tfinger.fingerID == 1 ) {
                    finger_curr_x = ev.tfinger.x * WindowWidth;
                    finger_curr_y = ev.tfinger.y * WindowHeight;
                    if( is_hud_touch ) {
                        hud_on_release();
                    } else if( is_quick_shortcut_touch ) {
                        input_event *quick_shortcut = get_quick_shortcut_under_finger();
                        if( quick_shortcut ) {
                            last_input = *quick_shortcut;
                            if( get_option<bool>( "ANDROID_SHORTCUT_MOVE_FRONT" ) ) {
                                quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name(
                                                             touch_input_context.get_category() )];
                                reorder_quick_shortcut( qsl, quick_shortcut->get_first_input(), false );
                            }
                            quick_shortcut->shortcut_last_used_action_counter = g->get_user_action_counter();
                        } else {
                            // Get the quick shortcut that was originally touched
                            quick_shortcut = get_quick_shortcut_under_finger( true );
                            if( quick_shortcut &&
                                ticks - finger_down_time <= static_cast<Uint64>( get_option<int>( "ANDROID_INITIAL_DELAY" ) )
                                &&
                                finger_curr_y < finger_down_y &&
                                finger_down_y - finger_curr_y > std::abs( finger_down_x - finger_curr_x ) ) {
                                // a flick up was detected, remove the quick shortcut!
                                quick_shortcuts_t &qsl = quick_shortcuts_map[get_quick_shortcut_name(
                                                             touch_input_context.get_category() )];
                                qsl.remove( *quick_shortcut );
                            }
                        }
                    } else {
                        if( is_two_finger_touch ) {
                            // handle zoom in/out
                            if( is_default_mode ) {
                                float x1 = ( finger_curr_x - finger_down_x );
                                float y1 = ( finger_curr_y - finger_down_y );
                                float d1 = std::sqrt( x1 * x1 + y1 * y1 );

                                float x2 = ( second_finger_curr_x - second_finger_down_x );
                                float y2 = ( second_finger_curr_y - second_finger_down_y );
                                float d2 = std::sqrt( x2 * x2 + y2 * y2 );

                                float longest_window_edge = std::max( WindowWidth, WindowHeight );

                                if( std::max( d1, d2 ) < get_option<float>( "ANDROID_DEADZONE_RANGE" ) * longest_window_edge ) {
                                    last_input = input_event( get_key_event_from_string(
                                                                  get_option<std::string>( "ANDROID_2_TAP_KEY" ) ), input_event_t::keyboard );
                                } else {
                                    float dot = ( x1 * x2 + y1 * y2 ) / ( d1 * d2 ); // dot product of two finger vectors, -1 to +1
                                    if( dot > 0.0f ) { // both fingers mostly heading in same direction, check for double-finger swipe gesture
                                        float dratio = d1 / d2;
                                        const float dist_ratio = 0.3f;
                                        if( dratio > dist_ratio &&
                                            dratio < ( 1.0f /
                                                       dist_ratio ) ) { // both fingers moved roughly the same distance, so it's a double-finger swipe!
                                            float xavg = 0.5f * ( x1 + x2 );
                                            float yavg = 0.5f * ( y1 + y2 );
                                            if( xavg > 0 && xavg > std::abs( yavg ) ) {
                                                last_input = input_event( get_key_event_from_string(
                                                                              get_option<std::string>( "ANDROID_2_SWIPE_LEFT_KEY" ) ), input_event_t::keyboard );
                                            } else if( xavg < 0 && -xavg > std::abs( yavg ) ) {
                                                last_input = input_event( get_key_event_from_string(
                                                                              get_option<std::string>( "ANDROID_2_SWIPE_RIGHT_KEY" ) ), input_event_t::keyboard );
                                            } else if( yavg > 0 && yavg > std::abs( xavg ) ) {
                                                last_input = input_event( get_key_event_from_string(
                                                                              get_option<std::string>( "ANDROID_2_SWIPE_DOWN_KEY" ) ), input_event_t::keyboard );
                                            } else {
                                                last_input = input_event( get_key_event_from_string(
                                                                              get_option<std::string>( "ANDROID_2_SWIPE_UP_KEY" ) ), input_event_t::keyboard );
                                            }
                                        }
                                    } else {
                                        // both fingers heading in opposite direction, check for zoom gesture
                                        float down_x = finger_down_x - second_finger_down_x;
                                        float down_y = finger_down_y - second_finger_down_y;
                                        float down_dist = std::sqrt( down_x * down_x + down_y * down_y );

                                        float curr_x = finger_curr_x - second_finger_curr_x;
                                        float curr_y = finger_curr_y - second_finger_curr_y;
                                        float curr_dist = std::sqrt( curr_x * curr_x + curr_y * curr_y );

                                        const float zoom_ratio = 0.9f;
                                        if( curr_dist < down_dist * zoom_ratio ) {
                                            last_input = input_event( get_key_event_from_string(
                                                                          get_option<std::string>( "ANDROID_PINCH_IN_KEY" ) ), input_event_t::keyboard );
                                        } else if( curr_dist > down_dist / zoom_ratio ) {
                                            last_input = input_event( get_key_event_from_string(
                                                                          get_option<std::string>( "ANDROID_PINCH_OUT_KEY" ) ), input_event_t::keyboard );
                                        }
                                    }
                                }
                            }
                        } else if( ticks - finger_down_time <= static_cast<Uint64>(
                                       get_option<int>( "ANDROID_INITIAL_DELAY" ) ) ) {
                            handle_finger_input( ticks );
                        }
                    }
                    second_finger_down_x = second_finger_curr_x = finger_down_x = finger_curr_x = -1.0f;
                    second_finger_down_y = second_finger_curr_y = finger_down_y = finger_curr_y = -1.0f;
                    is_two_finger_touch = false;
                    finger_down_time = 0;
                    finger_repeat_time = 0;
                    is_hud_touch = false;
                    needupdate = true; // ensure virtual joystick and quick shortcuts are updated properly
                    refresh_display(); // as above, but actually redraw it now as well
                } else if( ev.tfinger.fingerID == 2 ) {
                    if( is_two_finger_touch ) {
                        // on second finger release, just remember the x/y position so we can calculate delta once first finger is done
                        // is_two_finger_touch will be reset when first finger lifts (see above)
                        second_finger_curr_x = ev.tfinger.x * WindowWidth;
                        second_finger_curr_y = ev.tfinger.y * WindowHeight;
                    }
                }

                break;
#endif

            case SDL_EVENT_QUIT:
                quit = true;
                break;
        }
        if( text_refresh && !is_repeat ) {
            break;
        }
    }
    bool resized = false;
    if( resize_dims.has_value() ) {
        restore_on_out_of_scope<input_event> prev_last_input( last_input );
        needupdate = resized = handle_resize( resize_dims.value().x, resize_dims.value().y );
    }
    // resizing already reinitializes the render target
    if( !resized && render_target_reset ) {
        throwErrorIf( !SetupRenderTarget(), "SetupRenderTarget failed" );
        reinitialize_framebuffer( true );
        needupdate = true;
        restore_on_out_of_scope<input_event> prev_last_input( last_input );
        // FIXME: SDL_RENDER_TARGETS_RESET only seems to be fired after the first redraw
        // when restoring the window after system sleep, rather than immediately
        // on focus gain. This seems to mess up the first redraw and
        // causes black screen that lasts ~0.5 seconds before the screen
        // contents are redrawn in the following code.
        ui_manager::invalidate( rectangle<point>( point_zero, point( WindowWidth, WindowHeight ) ), false );
        ui_manager::redraw_invalidated();
    }
    if( needupdate ) {
        try_sdl_update();
    }
    if( quit ) {
        exit_handler( 0 );
    }
}

//***********************************
//Pseudo-Curses Functions           *
//***********************************

// Calculates the new width of the window
int projected_window_width()
{
    return get_option<int>( "TERMINAL_X" ) * fontwidth;
}

// Calculates the new height of the window
int projected_window_height()
{
    return get_option<int>( "TERMINAL_Y" ) * fontheight;
}

#if !defined(__ANDROID__)
// Measures scaling factor for high-dpi displays
static std::pair<float, float> get_display_scale( int display_index )
{
    SDL_Window *w = SDL_CreateWindow( "probe", 16, 16,
                                      SDL_WINDOW_HIDDEN | SDL_WINDOW_HIGH_PIXEL_DENSITY );
    if( !w ) {
        return std::make_pair( 1.0f, 1.0f );
    }
    SDL_SetWindowPosition( w, SDL_WINDOWPOS_CENTERED_DISPLAY( display_index ),
                           SDL_WINDOWPOS_CENTERED_DISPLAY( display_index ) );

    int lw, lh;
    SDL_GetWindowSize( w, &lw, &lh );
    int pw, ph;
    SDL_GetWindowSizeInPixels( w, &pw, &ph );
    SDL_DestroyWindow( w );

    float scale_w = lw ? static_cast<float>( pw ) / static_cast<float>( lw ) : 1.0f;
    float scale_h = lh ? static_cast<float>( ph ) / static_cast<float>( lh ) : 1.0f;
    return std::make_pair( scale_w, scale_h );
}
#endif

static void init_term_size_and_scaling_factor()
{
    scaling_factor = 1;
    point terminal( get_option<int>( "TERMINAL_X" ), get_option<int>( "TERMINAL_Y" ) );

#if !defined(__ANDROID__)

    if( get_option<std::string>( "SCALING_FACTOR" ) == "2" ) {
        scaling_factor = 2;
    } else if( get_option<std::string>( "SCALING_FACTOR" ) == "4" ) {
        scaling_factor = 4;
    }

    if( scaling_factor > 1 ) {

        int max_width, max_height;

        const int current_display_idx = std::stoi( get_option<std::string>( "DISPLAY" ) );
        int display_count = 0;
        SDL_DisplayID *display_list = SDL_GetDisplays( &display_count );
        const SDL_DisplayID current_display_id = ( display_list && current_display_idx < display_count )
                ? display_list[current_display_idx]
                : SDL_GetPrimaryDisplay();
        SDL_free( display_list );

        const SDL_DisplayMode *current_display = SDL_GetDesktopDisplayMode( current_display_id );

        if( current_display ) {
            if( get_option<std::string>( "FULLSCREEN" ) == "no" ) {

                // Make a maximized test window to determine maximum windowed size
                SDL_Window_Ptr test_window;
                test_window.reset( SDL_CreateWindow( "test_window",
                                                     FULL_SCREEN_WIDTH * fontwidth,
                                                     FULL_SCREEN_HEIGHT * fontheight,
                                                     SDL_WINDOW_RESIZABLE | SDL_WINDOW_HIGH_PIXEL_DENSITY | SDL_WINDOW_MAXIMIZED
                                                   ) );
                SDL_SetWindowPosition( test_window.get(),
                                       SDL_WINDOWPOS_CENTERED_DISPLAY( current_display_idx ),
                                       SDL_WINDOWPOS_CENTERED_DISPLAY( current_display_idx ) );

                SDL_GetWindowSizeInPixels( test_window.get(), &max_width, &max_height );

                // If the video subsystem isn't reset the test window messes things up later
                test_window.reset();
                SDL_QuitSubSystem( SDL_INIT_VIDEO );
                SDL_InitSubSystem( SDL_INIT_VIDEO );

            } else {
                // For fullscreen or window borderless maximum size is the display size
                auto [ dpi_scale_w, dpi_scale_h ] = get_display_scale( current_display_idx );
                max_width = static_cast<int>( dpi_scale_w * current_display->w );
                max_height = static_cast<int>( dpi_scale_h * current_display->h );
            }
        } else {
            dbg( DL::Warn ) << "Failed to get current Display Mode, assuming infinite display size.";
            max_width = INT_MAX;
            max_height = INT_MAX;
        }

        if( terminal.x * fontwidth > max_width ||
            FULL_SCREEN_WIDTH * fontwidth * scaling_factor > max_width ) {
            if( FULL_SCREEN_WIDTH * fontwidth * scaling_factor > max_width ) {
                dbg( DL::Warn ) << "SCALING_FACTOR set too high for display size, resetting to 1";
                scaling_factor = 1;
                terminal.x = max_width / fontwidth;
                terminal.y = max_height / fontheight;
                get_options().get_option( "SCALING_FACTOR" ).setValue( "1" );
            } else {
                terminal.x = max_width / fontwidth;
            }
        }

        if( terminal.y * fontheight > max_height ||
            FULL_SCREEN_HEIGHT * fontheight * scaling_factor > max_height ) {
            if( FULL_SCREEN_HEIGHT * fontheight * scaling_factor > max_height ) {
                dbg( DL::Warn ) << "SCALING_FACTOR set too high for display size, resetting to 1";
                scaling_factor = 1;
                terminal.x = max_width / fontwidth;
                terminal.y = max_height / fontheight;
                get_options().get_option( "SCALING_FACTOR" ).setValue( "1" );
            } else {
                terminal.y = max_height / fontheight;
            }
        }

        terminal.x -= terminal.x % scaling_factor;
        terminal.y -= terminal.y % scaling_factor;

        terminal.x = std::max( FULL_SCREEN_WIDTH * scaling_factor, terminal.x );
        terminal.y = std::max( FULL_SCREEN_HEIGHT * scaling_factor, terminal.y );

        get_options().get_option( "TERMINAL_X" ).setValue(
            std::max( FULL_SCREEN_WIDTH * scaling_factor, terminal.x ) );
        get_options().get_option( "TERMINAL_Y" ).setValue(
            std::max( FULL_SCREEN_HEIGHT * scaling_factor, terminal.y ) );

        get_options().save();
    }

#endif //__ANDROID__

    TERMINAL_WIDTH = terminal.x / scaling_factor;
    TERMINAL_HEIGHT = terminal.y / scaling_factor;
}

//Basic Init, create the font, backbuffer, etc
void catacurses::init_interface()
{
    last_input = input_event();
    inputdelay = -1;

    InitSDL();

    get_options().init();
    get_options().load();
    get_options().save();

    font_loader fl;
    fl.load();
    fl.fontwidth = get_option<int>( "FONT_WIDTH" );
    fl.fontheight = get_option<int>( "FONT_HEIGHT" );
    fl.fontsize = get_option<int>( "FONT_SIZE" );
    fl.fontblending = get_option<bool>( "FONT_BLENDING" );
    fl.map_fontsize = get_option<int>( "MAP_FONT_SIZE" );
    fl.map_fontwidth = get_option<int>( "MAP_FONT_WIDTH" );
    fl.map_fontheight = get_option<int>( "MAP_FONT_HEIGHT" );
    fl.overmap_fontsize = get_option<int>( "OVERMAP_FONT_SIZE" );
    fl.overmap_fontwidth = get_option<int>( "OVERMAP_FONT_WIDTH" );
    fl.overmap_fontheight = get_option<int>( "OVERMAP_FONT_HEIGHT" );
    ::fontwidth = fl.fontwidth;
    ::fontheight = fl.fontheight;

    init_term_size_and_scaling_factor();

    WinCreate();

    dbg( DL::Info ) << "Initializing SDL Tiles context";
    tilecontext = std::make_shared<cata_tiles>( renderer, geometry );
    const auto tilesName = get_option<std::string>( "TILES" );
    const auto omTilesName = get_option<std::string>( "OVERMAP_TILES" );
    try {
        std::vector<mod_id> dummy;
        tilecontext->load_tileset(
            tilesName,
            dummy,
            /*precheck=*/true,
            /*force=*/false,
            /*pump_events=*/true
        );
    } catch( const std::exception &err ) {
        dbg( DL::Error ) << "failed to check for tileset: " << err.what();
        // use_tiles is the cached value of the USE_TILES option.
        // most (all?) code refers to this to see if cata_tiles should be used.
        // Setting it to false disables this from getting used.
        use_tiles = false;
    }
    if( tilesName == omTilesName ) {
        overmap_tilecontext = tilecontext;
    } else {
        try {
            overmap_tilecontext = std::make_shared<cata_tiles>( renderer, geometry );
            std::vector<mod_id> dummy;
            overmap_tilecontext->load_tileset(
                omTilesName,
                dummy,
                /*precheck=*/true,
                /*force=*/false,
                /*pump_events=*/true
            );
        } catch( const std::exception &err ) {
            dbg( DL::Error ) << "failed to check for overmap tileset: " << err.what();
            // use_tiles is the cached value of the USE_TILES option.
            // most (all?) code refers to this to see if cata_tiles should be used.
            // Setting it to false disables this from getting used.
            use_tiles = false;
        }
    }
    color_loader<SDL_Color>().load( windowsPalette );
    init_colors();

    // initialize sound set
    load_soundset();

    try {
        font = std::make_unique<FontFallbackList>( renderer, format, fl.fontwidth, fl.fontheight,
                windowsPalette, fl.typeface, fl.fontsize, fl.fontblending );
        map_font = std::make_unique<FontFallbackList>( renderer, format, fl.map_fontwidth,
                   fl.map_fontheight,
                   windowsPalette, fl.map_typeface, fl.map_fontsize, fl.fontblending );
        overmap_font = std::make_unique<FontFallbackList>( renderer, format, fl.overmap_fontwidth,
                       fl.overmap_fontheight,
                       windowsPalette, fl.overmap_typeface, fl.overmap_fontsize, fl.fontblending );
    } catch( std::exception &e ) {
        font.reset();
        map_font.reset();
        overmap_font.reset();
        throw;
    }

    stdscr = newwin( get_terminal_height(), get_terminal_width(), point_zero );
    //newwin calls `new WINDOW`, and that will throw, but not return nullptr.

#if defined(__ANDROID__)
    // Make sure we initialize preview_terminal_width/height to sensible values
    preview_terminal_width = TERMINAL_WIDTH * fontwidth;
    preview_terminal_height = TERMINAL_HEIGHT * fontheight;
#endif
}

// This is supposed to be called from init.cpp, and only from there.
void load_tileset()
{
    if( !tilecontext || !use_tiles ) {
        return;
    }
    const auto tilesName = get_option<std::string>( "TILES" );
    const auto omTilesName = get_option<std::string>( "OVERMAP_TILES" );
    tilecontext->load_tileset(
        tilesName,
        world_generator->active_world->info->active_mod_order,
        /*precheck=*/false,
        /*force=*/false,
        /*pump_events=*/true
    );
    tilecontext->do_tile_loading_report( []( const std::string & str ) {
        DebugLog( DL::Info, DC::Main ) << str;
    } );

    if( tilesName == omTilesName ) {
        overmap_tilecontext = tilecontext;
    } else {
        if( overmap_tilecontext ) {
            overmap_tilecontext = std::make_shared<cata_tiles>( renderer, geometry );
            overmap_tilecontext->load_tileset(
                omTilesName,
                world_generator->active_world->info->active_mod_order,
                /*precheck=*/false,
                /*force=*/false,
                /*pump_events=*/true
            );
            overmap_tilecontext->do_tile_loading_report( []( const std::string & str ) {
                DebugLog( DL::Info, DC::Main ) << str;
            } );
        }
    }
}

//Ends the terminal, destroy everything
void catacurses::endwin()
{
    tilecontext.reset();
    overmap_tilecontext.reset();
    font.reset();
    map_font.reset();
    overmap_font.reset();
    WinDestroy();
}

template<>
SDL_Color color_loader<SDL_Color>::from_rgb( const int r, const int g, const int b )
{
    SDL_Color result;
    result.b = b;       //Blue
    result.g = g;       //Green
    result.r = r;       //Red
    result.a = 0xFF;    // Opaque
    return result;
}

void input_manager::set_timeout( const int t )
{
    input_timeout = t;
    inputdelay = t;
}

void input_manager::pump_events()
{
    if( test_mode ) {
        return;
    }

    // Handle all events, but ignore any keypress
    CheckMessages();

    last_input = input_event();
    previously_pressed_key = 0;
}

// This is how we're actually going to handle input events, SDL getch
// is simply a wrapper around this.
input_event input_manager::get_input_event()
{
    ZoneScopedN( "sdl_input_get_input_event" );
    previously_pressed_key = 0;

    // standards note: getch is sometimes required to call refresh
    // see, e.g., http://linux.die.net/man/3/getch
    // so although it's non-obvious, that refresh() call (and maybe InvalidateRect?) IS supposed to be there
    // however, the refresh call has not effect when nothing has been drawn, so
    // we can skip it if `needupdate` is false to improve performance during mouse
    // move events.
    if( needupdate ) {
        ZoneScopedN( "sdl_input_wrefresh" );
        wrefresh( catacurses::stdscr );
    }

    if( inputdelay < 0 ) {
        ZoneScopedN( "sdl_input_wait_blocking" );
        do {
            CheckMessages();
            if( last_input.type != input_event_t::error ) {
                break;
            }
            SDL_Delay( 1 );
        } while( last_input.type == input_event_t::error );
    } else if( inputdelay > 0 ) {
        ZoneScopedN( "sdl_input_wait_timed" );
        Uint64 starttime = SDL_GetTicks();
        Uint64 endtime = 0;
        bool timedout = false;
        do {
            CheckMessages();
            endtime = SDL_GetTicks();
            if( last_input.type != input_event_t::error ) {
                break;
            }
            SDL_Delay( 1 );
            timedout = endtime >= starttime + inputdelay;
            if( timedout ) {
                last_input.type = input_event_t::timeout;
            }
        } while( !timedout );
    } else {
        ZoneScopedN( "sdl_input_poll_once" );
        CheckMessages();
    }

    if( last_input.type == input_event_t::mouse ) {
        float mx, my;
        SDL_GetMouseState( &mx, &my );
        last_input.mouse_pos.x = static_cast<int>( mx );
        last_input.mouse_pos.y = static_cast<int>( my );
    } else if( last_input.type == input_event_t::keyboard ) {
        previously_pressed_key = last_input.get_first_input();
#if defined(__ANDROID__)
        android_vibrate();
#endif
    }
#if defined(__ANDROID__)
    else if( last_input.type == input_event_t::gamepad ) {
        android_vibrate();
    }
#endif

    return last_input;
}

bool gamepad_available()
{
    return joystick != nullptr;
}

void rescale_tileset( float size )
{
    tilecontext->set_draw_scale( size );
}

static window_dimensions get_window_dimensions( const catacurses::window &win,
        point pos, point size )
{
    window_dimensions dim;
    if( use_tiles && g && win == g->w_terrain ) {
        // tiles might have different dimensions than standard font
        dim.scaled_font_size.x = tilecontext->get_tile_width();
        dim.scaled_font_size.y = tilecontext->get_tile_height();
    } else if( map_font && g && win == g->w_terrain ) {
        // map font (if any) might differ from standard font
        dim.scaled_font_size.x = map_font->width;
        dim.scaled_font_size.y = map_font->height;
    } else if( overmap_font && g && win == g->w_overmap ) {
        if( use_tiles && use_tiles_overmap ) {
            // tiles might have different dimensions than standard font
            dim.scaled_font_size.x = overmap_tilecontext->get_tile_width();
            dim.scaled_font_size.y = overmap_tilecontext->get_tile_height();
        } else {
            dim.scaled_font_size.x = overmap_font->width;
            dim.scaled_font_size.y = overmap_font->height;
        }
    } else {
        dim.scaled_font_size.x = fontwidth;
        dim.scaled_font_size.y = fontheight;
    }

    // multiplied by the user's specified scaling factor regardless of whether tiles are in use
    dim.scaled_font_size *= get_scaling_factor();

    if( win ) {
        cata_cursesport::WINDOW *const pwin = win.get<cata_cursesport::WINDOW>();
        dim.window_pos_cell = pwin->pos;
        dim.window_size_cell.x = pwin->width;
        dim.window_size_cell.y = pwin->height;
    } else {
        dim.window_pos_cell = pos;
        dim.window_size_cell = size;
    }

    // the window position is *always* in standard font dimensions!
    dim.window_pos_pixel = point( dim.window_pos_cell.x * fontwidth,
                                  dim.window_pos_cell.y * fontheight );
    // But the size of the window is in the font dimensions of the window.
    dim.window_size_pixel.x = dim.window_size_cell.x * dim.scaled_font_size.x;
    dim.window_size_pixel.y = dim.window_size_cell.y * dim.scaled_font_size.y;

    return dim;
}

window_dimensions get_window_dimensions( const catacurses::window &win )
{
    return get_window_dimensions( win, point_zero, point_zero );
}

window_dimensions get_window_dimensions( point pos, point size )
{
    return get_window_dimensions( {}, pos, size );
}

auto get_sdl_display_buffer_size() -> point
{
    if( !display_buffer ) { return point_zero; }

    auto width = 0.0f;
    auto height = 0.0f;

    if( !SDL_GetTextureSize( display_buffer.get(), &width, &height ) ) {
        return point_zero;
    }
    return point( width, height );
}

auto get_sdl_window_size() -> point
{
    return point( std::max( 1, WindowWidth / scaling_factor ),
                  std::max( 1, WindowHeight / scaling_factor ) );
}

auto get_sdl_font_size() -> point
{
    return point( fontwidth, fontheight );
}

void clear_sdl_display_buffer()
{
    if( !renderer || !display_buffer ) { return; }

    SetRenderTarget( renderer, display_buffer );
    ClearScreen();
}

void clear_sdl_display_buffer_before_redraw()
{
    clear_display_buffer_before_redraw = true;
    reinitialize_framebuffer( true );
}

std::optional<tripoint_bub_ms> input_context::get_coordinates( const catacurses::window
        &capture_win_ )
{
    if( !coordinate_input_received ) {
        return std::nullopt;
    }

    const catacurses::window &capture_win = capture_win_ ? capture_win_ : g->w_terrain;
    const window_dimensions dim = get_window_dimensions( capture_win );

    const int &fw = dim.scaled_font_size.x;
    const int &fh = dim.scaled_font_size.y;
    point win_min = dim.window_pos_pixel;
    point win_size = dim.window_size_pixel;
    const point win_max = win_min + win_size;

    // Translate mouse coordinates to map coordinates based on tile size
    // Check if click is within bounds of the window we care about
    const inclusive_rectangle<point> win_bounds( win_min, win_max );
    if( !win_bounds.contains( coordinate ) ) {
        return std::nullopt;
    }

    point_bub_ms view_offset;
    if( capture_win == g->w_terrain ) {
        view_offset = g->ter_view_p.xy();
    }

    const point screen_pos = coordinate - win_min;
    point_bub_ms p;
    const auto iso = capture_win == g->w_overmap
                     ? use_tiles_overmap && overmap_tilecontext && overmap_tilecontext->tile_iso
                     : tile_iso;
    if( iso && use_tiles ) {
        const float win_mid_x = win_min.x + win_size.x / 2.0f;
        const float win_mid_y = -win_min.y + win_size.y / 2.0f;
        const int screen_col = std::round( ( screen_pos.x - win_mid_x ) / ( fw / 2.0 ) );
        const int screen_row = std::round( ( screen_pos.y - win_mid_y ) / ( fw / 4.0 ) );
        const point_rel_ms selected( ( screen_col - screen_row ) / 2, ( screen_row + screen_col ) / 2 );
        p = view_offset + selected;
    } else {
        const point_rel_ms selected( screen_pos.x / fw, screen_pos.y / fh );
        p = view_offset + selected - dim.window_size_cell / 2;
    }

    return tripoint_bub_ms( p, g->get_levz() );
}

int get_terminal_width()
{
    return TERMINAL_WIDTH;
}

int get_terminal_height()
{
    return TERMINAL_HEIGHT;
}

int get_scaling_factor()
{
    return scaling_factor;
}

static int map_font_width()
{
    if( use_tiles && tilecontext ) {
        return tilecontext->get_tile_width();
    }
    return ( map_font ? map_font.get() : font.get() )->width;
}

static int map_font_height()
{
    if( use_tiles && tilecontext ) {
        return tilecontext->get_tile_height();
    }
    return ( map_font ? map_font.get() : font.get() )->height;
}

static int overmap_font_width()
{
    if( use_tiles && overmap_tilecontext && use_tiles_overmap ) {
        return overmap_tilecontext->get_tile_width();
    }
    return ( overmap_font ? overmap_font.get() : font.get() )->width;
}

static int overmap_font_height()
{
    if( use_tiles && overmap_tilecontext && use_tiles_overmap ) {
        return overmap_tilecontext->get_tile_height();
    }
    return ( overmap_font ? overmap_font.get() : font.get() )->height;
}

void to_map_font_dim_width( int &w )
{
    w = ( w * fontwidth ) / map_font_width();
}

void to_map_font_dim_height( int &h )
{
    h = ( h * fontheight ) / map_font_height();
}

void to_map_font_dimension( int &w, int &h )
{
    to_map_font_dim_width( w );
    to_map_font_dim_height( h );
}

void from_map_font_dimension( int &w, int &h )
{
    w = ( w * map_font_width() + fontwidth - 1 ) / fontwidth;
    h = ( h * map_font_height() + fontheight - 1 ) / fontheight;
}

void to_overmap_font_dimension( int &w, int &h )
{
    w = ( w * fontwidth ) / overmap_font_width();
    h = ( h * fontheight ) / overmap_font_height();
}

bool is_draw_tiles_mode()
{
    return use_tiles;
}

/** Saves a screenshot of the current viewport, as a PNG file, to the given location.
* @param file_path: A full path to the file where the screenshot should be saved.
* @returns `true` if the screenshot generation was successful, `false` otherwise.
*/
bool save_screenshot( const std::string &file_path )
{
    // SDL3: SDL_RenderReadPixels returns a new SDL_Surface* owned by caller.
    auto readback = SDL_Surface_Ptr( SDL_RenderReadPixels( renderer.get(), nullptr ) );
    if( printErrorIf( !readback, "save_screenshot: cannot read data from SDL_Renderer." ) ) {
        return false;
    }

    // Save screenshot as PNG file
    const bool ok = !printErrorIf( !IMG_SavePNG( readback.get(), file_path.c_str() ),
                                   std::string( "save_screenshot: cannot save screenshot file: " +
                                           file_path ).c_str() );
    return ok;
}

void repoint_overmap_tilecontext()
{
    overmap_tilecontext = std::make_shared<cata_tiles>( renderer, geometry );
}
#ifdef _WIN32
HWND getWindowHandle()
{
    return static_cast<HWND>( SDL_GetPointerProperty(
                                  SDL_GetWindowProperties( ::window.get() ),
                                  SDL_PROP_WINDOW_WIN32_HWND_POINTER,
                                  nullptr ) );
}
#endif

const SDL_Renderer_Ptr &get_sdl_renderer()
{
    return renderer;
}

auto set_sdl_renderer( SDL_Renderer_Ptr r ) -> void
{
    renderer = std::move( r );
}

const SDL_Window_Ptr &get_sdl_window()
{
    return window;
}


#endif // TILES
